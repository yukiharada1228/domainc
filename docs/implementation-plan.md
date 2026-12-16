# domainc — AIエージェント向け実装計画書

Version: 0.1 / Draft / 独立OSS

## 1. ミッション
Lean 4で業務ドメインを定義し、実行可能な純粋関数、型、状態遷移図、テストを同じ仕様から生成する。明示された不変条件をLeanで証明し、段階的にコード生成の意味保存性を検証する。Koyukiその他のアプリケーションフレームワークに依存しない。

### 非目標
Web API、ORM、DB、DI、UI、外部通信、業務要件の自動推測、任意のLeanプログラムの変換、任意の命題の自動証明は対象外。CRUDのうち純粋な状態更新だけは対象に含める。生成コードの外部ランタイム依存はゼロとする。

## 2. エージェントへの作業指示
- 最初にADRと最小の垂直スライスを作る。未確認のLean APIやライブラリを仮定せず、固定したツールチェーンでコンパイルして確認する。
- 各フェーズを独立したPRに分割し、テストとドキュメントを同時に更新する。失敗する検証を無効化して進めない。
- 仕様の変更、信頼境界の拡大、外部依存追加はADRに記録する。ライセンスはApache-2.0を候補とし、公開前に所有者の承認を得る。
- 未実装機能を成功扱いしない。証明の穴、未対応構文、意味論の差異は明示的に失敗させる。

## 3. アーキテクチャ
```mermaid
flowchart TD
  CLI[Go CLI] -->|versioned JSON / subprocess| L[Lean frontend]
  L --> P[Proof obligations]
  L --> I[Typed IR]
  P --> G[Verification gate]
  I --> G
  G --> B[Lean TypeScript backend]
  G --> D[Graph and test generators]
  B --> O[Standalone TypeScript]
```
Goは信頼される業務意味論を持たない。Lean側が構文解析・型検査・証明・IR構築・コード生成を担当する。Goは結果を配布するだけで、証明判定を独自に再実装しない。

## 4. リポジトリ
```text
domainc/
  cmd/domainc/main.go
  internal/{cli,project,toolchain,protocol,cache,runner}/
  compiler/
    lean-toolchain
    lakefile.toml
    DomainC/{DSL,Model,IR,Semantics,Frontend,Verification,Backend,Graph,TestGen,Protocol}/
    Main.lean
    Tests/
  protocol/v1.schema.json
  examples/{order,account,expense}/
  tests/{e2e,golden,differential,negative}/
  docs/{adr,spec,security}/
  .github/workflows/
  go.mod
  README.md
```
Leanモジュールは循環依存を禁止する。IRはCLI・バックエンドに依存しない。BackendはFrontendの構文に依存せずIRのみを受け取る。

## 5. ドメイン仕様とDSL
初期段階では独自構文よりもLeanの通常の型・関数と登録APIを優先する。DSLは安定した意味論の糖衣として後から導入する。以下は目標APIであり、実装済み構文ではない。
```lean
inductive OrderState where
  | draft | submitted | approved | shipped | cancelled
  deriving DecidableEq, Repr

inductive Command where
  | submit | approve | ship | cancel
  deriving DecidableEq, Repr

inductive DomainError where
  | invalidTransition
  deriving DecidableEq, Repr

def step : OrderState → Command → Except DomainError OrderState
  | .draft, .submit => .ok .submitted
  | .submitted, .approve => .ok .approved
  | .approved, .ship => .ok .shipped
  | .draft, .cancel => .ok .cancelled
  | .submitted, .cancel => .ok .cancelled
  | _, _ => .error .invalidTransition

theorem shipped_cannot_cancel :
    step .shipped .cancel = .error .invalidTransition := by rfl
```
最初の実装では有限状態・有限Commandを列挙し、stepの評価から遷移関係と表を導出する。後続フェーズで型付きRule DSLを正本とし、stepと関係を同時生成する。二重の手書き仕様は禁止。

### 5.1 Rule DSLの目標
各規則は安定ID、入力状態パターン、Command、guard、純粋な更新、イベント生成、失敗型を持つ。複数規則の重複は拒否するか、排他性の証明を要求する。暗黙の優先順位は採用しない。失敗は型付きResultで返し、例外を通常の業務制御に使わない。

### 5.2 データモデル
EntityはIDと状態、Value Objectはスマートコンストラクタ、Aggregateは状態と不変条件を持つ。時刻・乱数・外部照会結果は明示入力とする。イベントは値として返し、送信しない。認可判定も明示されたActor/Policy入力を使う。

## 6. 型付きIR
MVPの閉じた型集合: Bool, Unit, Nat, Int, Enum, Product, Sum, Option, Result。文字列・リスト・再帰は意味論とバックエンドの対応が確立した後に追加する。Nat/IntはTypeScript bigintへ変換する。浮動小数点、IO、unsafe、任意FFI、部分関数、任意高階関数は初期対象外。

IRは型付きコンテキストと式の型をインデックスに持つ設計を採用する。概念上の定義:
```lean
-- 擬似コード: 実装時に型検査を通すこと
inductive Ty where
  | bool | nat | int | unit
  | prod (a b : Ty)
  | sum (a b : Ty)
-- Expr : Context → Ty → Type
-- eval : Expr Γ τ → Env Γ → Denote τ
```
変数、リテラル、let、if、構造体構築、射影、タグ付き和、match、許可された算術・比較、静的な関数呼び出しを順次追加する。MVPの呼び出しグラフは非再帰。演算の型と意味は一箇所に定義する。IRのシリアライズ形式にはversionと安定IDを付け、読み込み時に再型検査する。

### 6.1 Frontend
Leanのelaboration後の宣言を取得し、明示登録されたエントリポイントだけを処理する。許可リスト方式でIRへloweringする。任意のExprを無制限に展開しない。未対応の定数、再帰、型クラス解決結果、暗黙引数は位置付き診断で拒否する。初期の有限状態方式は任意Lean関数のトランスパイルとは区別する。

## 7. 形式検証
### 7.1 必須証明義務
- 初期状態がInvariantを満たす。
- 任意の有効状態sとCommand cについて、step s c = ok s' ならInvariant s'。
- 実行関数と遷移関係のsoundness/completeness。
- 成功遷移の決定性、規則の排他性。
- 明示した業務安全性（例: 出荷済みからキャンセル不可）。

```lean
-- 概念的な証明義務
-- ∀ s c s', Inv s → step s c = .ok s' → Inv s'
-- ∀ s c s', step s c = .ok s' ↔ Transition s c s'
```
証明はLean kernelで検査する。有限列挙、simp、decide等を適切に利用するが、任意の命題を自動証明できると仮定しない。失敗時は義務IDと未解決ゴールを報告する。

### 7.2 信頼境界
`sorry` / `admit`、sorryAxへの推移的依存、未承認axiomを拒否する。宣言の依存関係を検査し、標準公理の許可リストをADRで固定する。native_decide等の追加信頼を要する証明方式は初期の厳格モードから除外し、導入時に信頼基盤を明記する。Leanの警告がないことだけを検証済みの根拠にしない。

### 7.3 検証ステータス
`model_verified`（仕様の証明成立）、`ir_verified`（loweringの意味保存証明成立）、`backend_verified`（対象ASTの意味保存証明成立）、`emission_verified`（出力テキストまでの対応を検証）を別々に記録する。未証明は `not_verified`。差分テスト成功を形式証明に昇格させない。生成コードを一律にverifiedと表示しない。

## 8. 到達可能性と状態遷移図
有限状態は初期状態からBFSで探索する。visited集合、Command列挙、前駆情報を保持し、不変条件違反の最短反例を返す。全状態と到達可能状態を区別する。上限超過時はinconclusiveとし、完全探索済みと表示しない。無限状態の完全探索は対象外。guard付き抽象グラフは実際の到達可能性を保証しない旨を記録する。

Mermaid出力は安定したノードID、Command、guard、終端状態を持つ。成功遷移のみを既定表示し、失敗遷移は別オプションとする。グラフとコードは同一IRまたは同一の有限遷移表から生成する。

## 9. TypeScript backend
生成物はstrict TypeScript、外部依存なし。ES2020以上を初期ターゲットとする。タグ付きunion、Readonly型、明示的Resultを使用する。Readonlyは実行時不変性を保証しないため、生成関数は入力を変更せず、新しい値を返す。外部からの未検証JSONは生成するdecoderを通すか、型付き入力を前提とする契約を明示する。

```ts
export type Result<T, E> =
  | { readonly _tag: "Ok"; readonly value: T }
  | { readonly _tag: "Error"; readonly error: E };
```
Natの非負性は入力境界で検証し、必要に応じてブランド型とコンストラクタを生成する。bigintはJSONに直接変換できないため、通信・fixtureでは十進文字列のタグ付き表現を採用する。Lean Natの減算は飽和減算、Int除算・剰余はJSと意味が異なり得るため、初期は除算・剰余を拒否し、Nat減算は明示実装する。型名衝突、予約語、Unicode、文字列エスケープを検査する。

### 9.1 意味保存性ロードマップ
1. IR evaluatorをLeanで定義。
2. 対応するTypeScriptサブセットのASTと評価意味論をLeanで定義。
3. `evalTarget (compile e) = encode (evalIR e)` に相当する定理を型ごとに証明。
4. loweringの意味保存を証明し合成する。
5. pretty-printerとparserのround-trip、実際のJS実行系との対応を別途検証する。
対象ASTの証明だけでは現実のJSランタイムまで保証できない。初期リリースは信頼境界を文書化し、差分テストを補助として用いる。

## 10. Go CLI
Cobraを候補とする。標準ライブラリを優先し、依存を最小化する。コマンド:

| Command | 責務 |
|---|---|
| init | Leanプロジェクトと設定の雛形 |
| doctor | Lean/Lake/コンパイラ互換性確認 |
| check | 型検査・対応構文検査 |
| verify | 証明義務と信頼境界の検査 |
| generate --target typescript | 検証ゲートを通過したコード生成 |
| explore --max-states N | 有限到達可能性探索 |
| graph --format mermaid | 遷移図生成 |
| testgen | テストfixture生成 |
| version | CLI・protocol・compiler version |

設定例（提案）:
```toml
schema_version = 1
[project]
root = "."
entry = "Domain.Order"
[compiler]
verification = "strict"
[output]
target = "typescript"
dir = "generated"
```
Goはcontext付きexecでLean workerを起動する。シェル経由でコマンドを組み立てない。timeout、キャンセル、終了コード、stderr、出力上限を管理する。プロジェクトのLeanバージョンを固定し、暗黙の最新版インストールは禁止。GoバイナリだけでLeanが不要になるとは宣伝しない。

## 11. プロトコル
初期は1リクエスト1プロセス、stdin/stdout JSON、ログはstderr。JSON Schemaを正本とする。stdoutの余分な文字列はプロトコルエラー。workerは一時領域に生成物を出力し、Goが検査して公開する。
```json
{"version":1,"id":"req-1","method":"generate","params":{"entry":"Domain.Order","target":"typescript","strict":true}}
```
```json
{"version":1,"id":"req-1","status":"ok","diagnostics":[],"verification":{"model":"verified","ir":"not_verified","backend":"not_verified","emission":"not_verified"},"artifacts":[{"path":"order.ts","sha256":"<computed>"}]}
```
診断はcode、severity、message、file、line、column、obligationIdを持つ。終了コード案: 0成功、1入力/型エラー、2証明失敗、3未対応、4ツールチェーン/プロトコルエラー、5探索不確定、6内部エラー。厳格モードは必須モデル証明を要求し、全段階の証明を要求するモードは別に設ける。

## 12. セキュリティ・再現性
Leanのマクロ・elaborator・ビルド処理は任意コード実行につながり得る。未信頼プロジェクトを通常のCLI実行で安全に扱えるとは主張しない。CIでは権限を最小化し、未信頼PRにsecretを渡さない。隔離実行は将来の別機能とする。
出力パスは相対パスのみ、親ディレクトリ遡及・symlink経由の逸脱を拒否。生成専用ディレクトリで一時生成し、検証後に公開する。手書きファイルを上書きしない。失敗時に既存成果物を破壊しない。
キャッシュキーは入力の推移的依存、Lean/toolchain、compiler、設定、target、protocolのハッシュを含む。MVPはキャッシュなしでもよい。時刻や絶対パスを生成物に埋め込まない。同じ入力で同じバイト列を出力する。

## 13. テスト戦略
- Lean: IR評価、型、証明義務、正例とコンパイル失敗を検査する負例。
- Go: fake workerを使うprotocol/timeout/cancel/path検証、CLI終了コード。
- Golden: TS・Mermaid・manifestの安定出力。
- Differential: 同じ入力をLean evaluatorと実際のTypeScript/JSで評価し比較。
- Property: Nat非負、失敗時の入力不変、決定性、遷移の整合性。
- E2E: initから生成、tsc strict、実行、証明失敗時の生成拒否まで。

Orderでは5状態×4 Commandの20組を全列挙し、6成功・14失敗を検証する。Accountでは残高0、出金0、同額、残高超過、負の外部入力、2^53超の値を検査する。Expenseでは承認権限と差戻しを扱う。生成テストは仕様との整合性を検査するもので、業務要件そのものの妥当性は独立した手書き受入テストで確認する。

## 14. 実装フェーズと受入基準

### P0: 技術スパイク・ADR
- LeanとGoのバージョン固定、Lake executableの起動、GoからJSON往復。
- ADR: 独立OSS、Lean意味論、Go shell、型付きIR、証明信頼境界、数値表現、配布方式。
- 完了条件: クリーン環境でビルド・JSON往復が成功。未確認APIを残さない。

### P1: 有限状態の垂直スライス
- Orderモデル、状態/Command列挙、step、遷移表、Lean証明、TS生成、Mermaid生成。
- Go CLIはgenerate/check/versionの最小実装。
- 完了条件: 20組の差分テスト成功、6成功遷移、出荷後キャンセル不可の証明、再生成が同一、外部依存なしのTSがstrictで通る。

### P2: Typed IRとPure Logic
- 型付きIR、evaluator、許可リストlowering、Account、Nat/Int、Result、record。
- 完了条件: Account境界テスト、未対応IO/再帰の拒否、bigint精度維持、型不整合IRの拒否。

### P3: 証明ゲートとRule DSL
- Rule登録、guard、更新、イベント、不変条件、関係と実行関数の導出、依存公理検査。
- 完了条件: 仕様を一箇所変更すると全生成物に反映。証明失敗・sorry依存・曖昧規則で生成拒否。既存成果物は保持。

### P4: 探索・テスト・開発体験
- BFS反例、上限、testgen、doctor、init、設定、manifest、診断、ドキュメント。
- 完了条件: 反例の再現、上限時inconclusive、クリーン環境でREADMEの手順が成功。

### P5: 配布と品質
- Linux/macOSを優先し、Windowsは検証できた場合のみ対応表に追加。GoReleaser候補、Lean workerのプラットフォーム別配布、checksum、SBOM、署名。
- 完了条件: 対応環境でインストールからE2Eまで成功、依存ライセンス確認、信頼境界公開。

### P6: Verified backend（MVP後）
- TSサブセット意味論、compileの意味保存定理、lowering証明、出力テキストの対応検証。
- 完了条件: 対応構文ごとの証明がkernelで通り、未対応構文を拒否。証明範囲をmanifestに正確に記録する。

### P7: 拡張（MVP後）
Rust/Go backend、より豊かなValue Object、リスト、制限付き再帰、抽象状態探索、IDE連携。追加ターゲットごとに意味論と差分テストを独立して実装する。

## 15. Issue分割と依存関係
| ID | 作業 | 依存 |
|---|---|---|
| D01 | リポジトリ・固定toolchain・CI | なし |
| D02 | JSON protocol・Go runner | D01 |
| D03 | Order仕様・有限列挙 | D01 |
| D04 | 遷移表と証明 | D03 |
| D05 | TS/Mermaid出力 | D04 |
| D06 | CLI generate・E2E | D02,D05 |
| D07 | Typed IR・evaluator | D01 |
| D08 | Frontend lowering | D07 |
| D09 | IR TS backend・Account | D07,D08 |
| D10 | Proof gate・公理監査 | D04,D08 |
| D11 | Rule DSL・イベント | D07,D10 |
| D12 | BFS・反例 | D11 |
| D13 | Testgen・差分テスト | D09,D11 |
| D14 | doctor/init/manifest | D06,D10 |
| D15 | 配布・セキュリティ・文書 | D12,D13,D14 |
| D16 | 対象AST意味論・意味保存証明 | D09 |
| D17 | lowering・出力対応証明 | D08,D16 |

## 16. CIとDefinition of Done
PRごとにGo test/vet、Lean build、証明監査、TS strict typecheck、golden差分、E2Eを実行する。対応OSでrelease smoke testを行う。テストのskipは理由と追跡Issueを必須とする。未実装機能を成功として返さない。CIで生成物の再生成差分を検出する。証明の穴がなく、仕様・実装・テスト・文書が一致して初めて完了とする。

## 17. 最初のエージェントへの指示
P0とP1だけを最初の作業範囲とする。全フェーズを一度に実装しない。まずADR、ディレクトリ構成、固定toolchain、JSON worker、Orderの垂直スライスを作成する。実際のコマンド、終了コード、テスト件数、証明済み範囲、未対応事項を報告する。設計変更が必要なら理由と代替案を提示する。P1の受入基準を満たした後にP2へ進む。

## 18. 未確定事項
プロジェクト名、ライセンス、対応OS、Lean/Goの具体的バージョン、既存Leanライブラリ採用、配布チャネルは未確定。LeanActionは必須依存とせず、必要性・保守性・ライセンスをスパイクで確認する。本書は設計案であり、コードのコンパイルや形式証明の実行結果を報告するものではない。
