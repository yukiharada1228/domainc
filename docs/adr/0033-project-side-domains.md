# ADR-0033: ドメインをプロジェクト側で登録する（#83）

- 状態: Accepted（所有者の判断: 2026-12-19。選択肢 1 を採用）
- 日付: 2026-12-17（提案）、2026-12-19（承認と実装）

## 文脈
実ドメイン検証（#78）で、新しいドメインを使うには、コンパイラ内部の `compiler/Registry.lean` と `compiler/lakefile.toml` を編集して再ビルドする必要があると分かった。利用者は自分のリポジトリにドメインを置けない。

一方、現在の信頼境界（`docs/security/trust-boundary.md`）は次のとおり:「未信頼の Lean プロジェクトを domainc で安全に扱えるとは主張しない。P1 は登録済みの同梱仕様のみを扱う」。Lean のマクロやエラボレータは任意のコードを実行できる。プロジェクト側の `.lean` を domainc がコンパイルして読み込むと、**`domainc check` などをそのリポジトリで実行するだけで、そのリポジトリの Lean コードが実行される**ことになる（`make` や `npm install` と同じ性質）。検証の健全性（カーネル検査、公理監査、許可リスト、検証ゲート）は変わらないが、セキュリティ上の前提は変わる。

## 選択肢
1. **明示的なオプトインでプロジェクト側の登録を認める（推奨）**
   - `domainc.toml` に `[[domain]]`（name、module、source、safety、irDecls、abstraction など。Registry の Entry と同じ項目）を書く。
   - `[trust] run_project_lean = true` がなければ、読み込みを拒否してエラーで理由を示す。
   - CLI は、固定ツールチェーンの `lean` でプロジェクトのソースを `.domainc/build` にコンパイルする。外部から持ち込まれた `.olean` は受け付けず、毎回ソースのハッシュで再コンパイルの要否を判定する。
   - worker は、要求に含まれるエントリを登録済みのエントリと同じ検証ゲートと監査にかける。同名のエントリは拒否する。
   - trust-boundary.md を更新し、「オプトインしたプロジェクトの Lean コードは実行される」と明記する。
2. **登録を補助するコマンドだけを用意する**: `domainc register` が Registry.lean と lakefile.toml への追記を生成する。セキュリティ上の前提は変わらないが、コンパイラのディレクトリを書き換える運用は残る。
3. **隔離実行**（サンドボックス内でのコンパイル）: 安全だが、OS ごとの実装が必要で範囲が大きい。将来の別エピック。

## 決定
**選択肢 1 を採用する**（所有者の判断、2026-12-19）。既定はオフで、設定ファイルで明示的に許可したときだけ、プロジェクト側の Lean コードをコンパイルして読み込む。

### 設定のキー（`domainc.toml`）
```toml
[trust]
run_project_lean = true      # 明示的な許可。書かなければ false

[[domain]]                   # 1 つのエントリ。複数書ける
name = "Booking.Rooms"       # エントリ名（--entry で指定する）
module = "Booking"           # Lean のモジュール名
source = "spec/Booking.lean" # プロジェクトのルートからの相対パス
safety = ["Booking.no_overlap"]
ir_decls = ["Booking.decide", "Booking.evolve"]
data_decider = true
abstraction = ["Booking.absState", "Booking.decide", "Booking.evolve"]
abstract_domain = "Booking.isValid"
event_schemas = ["Booking.Event"]
# machine / decider / invariant_check / upcasts も Registry の Entry と同じ意味で書ける
```
- 設定パーサは、上の形式（`[[domain]]`、真偽値、1 行の文字列配列）だけを受け付ける。不明なキーはエラーにする。
- `source` は `.lean` で終わる相対パスで、`..`、絶対パス、空の要素は拒否する。Lean の名前の形も検査する。

### 許可がないとき
- CLI は、`--entry` がプロジェクト側のエントリなら、Lean を一切起動せずに拒否する。
  - エラー: `E_PROJECT_LEAN_NOT_TRUSTED`
  - 終了コード: 入力エラー
  - 案内: 理由と、`[trust] run_project_lean = true` の書き方を表示する。
- 出力ディレクトリも作らない。

### 読み込む範囲とビルド
- 許可があるとき、CLI は `.domainc/build` を毎回削除して作り直す。そのうえで、設定に書かれた順に、要求されたドメインまでの `[[domain]]` の `source` をコンパイルする（前のドメインのモジュールを import できる。後ろのドメインが壊れていても影響しない。#134）。
- `verify` だけは、要求されたドメインのコンパイルが失敗しても worker に渡す。worker がソースを再エラボレーションして、エラーを義務に結び付けて表示する（`E_PROOF_FAILED`、#134）。ほかのコマンドでは `E_PROJECT_BUILD` になる。
  - 使う `lean` は、コンパイラのディレクトリの `lean-toolchain` で固定されたもの。
  - `LEAN_PATH` は、コンパイラのビルドとプロジェクトのビルドの 2 つだけ。
- 外部から持ち込まれた `.olean` は読み込まない。ビルドディレクトリは CLI が毎回作り直す。
- worker には、リクエストの `params.project`（`trust: true`、エントリ、ライブラリのパス、ルート）でエントリを渡す。
- worker は次の場合に、エントリを `E_PROJECT_ENTRY` で拒否する。
  - `trust` がない
  - エントリ名が組み込みのエントリと同じ
  - モジュール名が `DomainC` / `Init` / `Lean` / `Std` / `Lake` / `Registry` / `Main` / `Tests` で始まる、またはコンパイラのビルドに同名のモジュールがある
  - モジュールがプロジェクトのビルドにない
- 検索パスは、コンパイラのビルドが先、プロジェクトのビルドが後。

### 公理監査と検証ステータス
- 組み込みのエントリと同じ。カーネル検査、公理監査（`sorryAx` などは拒否）、許可リスト方式の lowering、翻訳検証、検証ゲートを、そのまま適用する。
- model / ir / backend / emission の意味も変わらない（emission は ADR-0030 のとおり not_verified）。
- `verify` は、プロジェクトのソースを再エラボレーションして、未解決のゴールを義務に結び付けて表示する。

### 組み込みのドメインとの共存
- `compiler/Registry.lean` のエントリは、これまでどおり使える。プロジェクト側のエントリは、設定に書いたプロジェクトでだけ有効になる。
- 名前の衝突は拒否する。プロジェクト側のエントリが、組み込みのエントリを置き換えることはない。

### セキュリティ上の前提の変更
- 許可したプロジェクトでは、`domainc verify` / `generate` などを実行すると、そのプロジェクトの Lean コード（マクロ、`#eval`、エラボレータ）が実行される。`make` や `npm install` と同じ性質を持つ。
- 許可しなければ、これまでどおりプロジェクトの Lean コードは実行されない。
- `docs/security/trust-boundary.md` を更新した。

## 検証
- 設定パーサの単体テスト: 受理する形式、既定でオフであること、拒否する形式（`..`、絶対パス、名前の形、配列の形、不明なキー、重複）。
- e2e `TestProjectDomains`（リポジトリの外を想定した一時ディレクトリで実行）:
  - 許可なし: `verify` / `generate` が `E_PROJECT_LEAN_NOT_TRUSTED` で拒否される。コンパイル時の `#eval` が書くマーカーファイル、`.domainc`、出力ディレクトリのどれも作られない。
  - 許可あり: `verify` が通る。`generate --backend verified` で `model=verified ir=verified backend=verified emission=not_verified` になり、マーカーファイルができる。
  - `sorry` の定理を持つプロジェクト側のエントリ: `E_PROOF_AXIOM`（`sorryAx`）で拒否され、何も生成されない。

## 追記: ソースからのビルドで、ライブラリ全体をビルドする（#245）
- 問題: README の手順（`cd compiler && lake build`）では、lakefile の既定のターゲットが `domainc-worker` だけだったので、DomainC のライブラリのうち worker から import されないモジュール（`DomainC.Model.DecideOk` など）がビルドされなかった。ソースからビルドした CLI で、`DecideOk` を import するプロジェクト側のドメイン（approval など）を使うと、check も生成も「object file … DecideOk.olean … does not exist」で失敗した。readme-smoke は組み込みのドメインしか使わないので、見逃していた（#239 のパッケージと同じ原因）
- 決定: lakefile の `defaultTargets` を `["domainc-worker", "DomainC"]` にする。`lake build` は、worker と、プロジェクト側のドメインが import するライブラリ全体をビルドする
- 確認: readme-smoke は、README の手順だけでビルドした後、`examples/approval` をコピーして check と verified 生成を行い、ir=verified を確かめる。lakefile を修正前に戻すと、readme-smoke はこの確認で失敗する
