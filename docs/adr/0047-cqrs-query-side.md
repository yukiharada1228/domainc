# ADR-0047: CQRS の Query 側（Read Model・Projection・クエリ）を `--arch clean` で生成する

- 状態: Proposed（2026-12-27。既定案で実装した。下の「所有者に求める判断」を参照）
- 関連: ADR-0046（クリーンアーキテクチャの構成。Command 側）、ADR-0028（Projection）、ADR-0018（Decider）、ADR-0030（emission は not_verified）

## 背景
ADR-0046 の構成が生成するのは Command 側（コマンド → `decide` → イベントの追記）だけで、参照のユースケースは生成していなかった。Projection（イベント列の fold）は ADR-0028 でモデル化し、定理 `Projection.run_append` を証明済みだが、生成の入力としては登録していなかった。

## 決定
Read Model とクエリをエントリに登録すると、`generate --arch clean` が Query 側の層も生成する。登録がなければ、出力は ADR-0046 のまま変わらない。

### 登録
| 項目 | 形 | Lean の型 |
|---|---|---|
| `projections` | 3 つ組の並び: Read Model の名前、初期値、ステップ | `initial : R`、`apply : R → Event → R` |
| `queries` | 2 つ組の並び: Read Model の名前、関数 | `query : R → 引数… → 結果` |

- `domainc.toml` では、`abstraction` と同じく文字列の配列で書く（`projections = ["billing", "S.billingInitial", "S.billingStep"]`）。`compiler/Registry.lean` では組のリストで書く。
- 初期値・ステップ・クエリは、IR の定義（`ir_decls` / `irDecls`）に入れる。testgen の fixture と、各言語の出力の照合の対象になる。
- **クエリは関数 1 つが 1 つのユースケース**になる。最初の引数が Read Model で、残りの引数（Lean の引数名）が入力になる。`query : ReadModel → Query → QueryResult` のように 1 つの関数にまとめる形にしなかったのは、コマンドと違って、クエリごとに結果の型が違うため。
- Read Model の型は何でもよい。書き込み側の fold（`initial` と `evolve`）を Read Model として登録することもできる。

### 生成物（ADR-0046 の構成への追加）
| 層 | ファイル | 内容 |
|---|---|---|
| application | `application/queries/<クエリ>` | InputData、InputPort、OutputData（結果と position）、OutputPort、Interactor |
| | `application/read_models` | Read Model の型、ストアの組、Projector |
| | `application/ports/read_model_store` | Read Model のストアのポート（モデルと position） |
| adapters | `adapters/gateways/in_memory_read_model_store` | メモリ上のストア |
| | コントローラ・プレゼンタ・schema・main | クエリのメソッド、`status: "ok"` の ViewModel、配線を追加 |

- **範囲**: Read Model は集約（イベントのストリーム）ごとに 1 つ。複数の集約をまたぐ一覧や検索は対象外。
- **position**: Read Model は、その集約のイベントを何件まで適用したかを持つ。クエリの結果にも付ける。
- **更新は同期**: Command 側の共通の手順が、イベントを追記したあとに `Projector.project` を呼ぶ。クエリは Read Model のストアだけを読む（イベントストアは読まない）。
- **追いつき**: `project` は、Read Model の position が追記の直前の版と違っていれば、イベントストアから不足分を読んで適用する。追記のあとで Read Model の更新に失敗しても、次の更新で自動的に追いつく。`catchUp` / `catch_up` は、集約を指定して追いつかせる（再構築にも使える）。
- **保存は条件つき**: `ReadModelStore.save` は、読んだときの position（`expectedPosition`）のままのときだけ保存し、違えば何も保存せずに false を返す。並行して実行されても、古い Projection が新しいものを上書きしない。Projector は false のとき読み直してやり直す（3 回まで）。
- **Read Model の更新の失敗は、受理したコマンドをエラーにしない**: イベントの追記が成功したあとで Read Model の更新が例外になっても、コマンドの結果は「受理」のまま返す。受理の OutputData と ViewModel に `readModelsCurrent`（すべての Read Model が最新か）を付ける。false のときは、次の更新か `catchUp` で追いつく。イベントの追記と Read Model の更新は 1 つのトランザクションではない。
- **非同期の配信は対象外**: イベントバス、購読、順序と重複の扱い、結果整合性の保証は生成しない。配信の層を自分で書く場合は、そこから `project`（または `catchUp`）を呼ぶ。

### 検証ゲート
- 登録した定義の型を、IR 上で検査する（初期値は定数、ステップは `R → Event → R` で Event は Decider のイベント型、クエリの最初の引数は `R`）。合わなければ `E_ARCH` で拒否する。
- 新しい証明義務は追加しない。生成する Projector は `initial` から `apply` を畳み込むだけで、これは定義により `Projection.run ⟨initial, apply⟩` である。当初は「Projection ごとに `run` との一致の定理を必須にする」ことを考えたが、初期値とステップを直接登録する形では、その定理は `rfl` になり、何も保証しないのでやめた。
- Read Model と書き込みモデルの整合性は、利用者が定理として書き、`safety` に登録する（必須にはしない）。

## 検証済みの範囲
- Subscription に Read Model `billing`（課金の合計・返金の合計・課金の回数）と、クエリ `billingNet`・`billingCovers` を追加した。次を Lean で証明し、`safety` に登録した。
  - `billing_matches_state`: どの履歴でも、Read Model の課金・返金の合計は、書き込みモデル（`replay`）のものと一致する。
  - `billing_refunded_le_charged`: 正当な履歴では、Read Model の返金の合計は課金の合計を超えない。
- これらは「同じ履歴を読めば一致する」ことの証明である。Read Model がどこまで追いついているか（遅れ）は、証明の対象外。
- 生成する層は配線だけで、**not_verified**（ADR-0030、ADR-0046 と同じ）。
- e2e `TestCleanArchitecture`: Subscription（両 backend）、Tricky（Read Model が 2 つ。リスト・Option・レコード・Int の結果）、Meter（書き込み側の fold を Read Model にする）について、同じシナリオの ViewModel が TypeScript と Python で、記録した期待値と一致する。シナリオは、クエリ、未知の集約（初期値と position 0）、不正なリクエスト、Read Model の保存が例外になった場合（コマンドは受理のまま `readModelsCurrent: false` になり、次の更新で追いつく）、保存が競合で拒否された場合（やり直して最新になる）を含む。メモリ上のストアが、古い position からの保存を拒否することも両言語で確かめる。Read Model を登録していないドメイン（Approval、Toggle）では、Query 側のファイルが出ないことも確かめる。
- e2e `TestCleanArchitectureReadModelRefusals`: ステップの型が違う、クエリの最初の引数が Read Model でない、IR の定義に入っていない、という登録を拒否し、何も書き出さない。
- Go の unit テスト: `domainc.toml` の `projections` / `queries` の検査。

## 所有者に求める判断
- 登録の書き方（文字列の配列を 3 つ組・2 つ組として読む）。
- クエリを「関数ごとに 1 つ」とすること。
- Read Model の更新を、既定で Command 側と同期にすること。

## 対象外（後回し）
- 非同期のイベント配信と、その整合性のモデル化・検証。
- Transactional Outbox、コマンドの冪等性（同じコマンドの再送の検出）。
- 実行の規則（追記・競合・Projection・復旧）そのものの形式化。生成する手順は、シナリオのテストで確かめているだけで、証明していない。
- 複数の集約をまたぐ Read Model。
- Read Model のスキーマの進化（作り直しは `catchUp` でできる）。
- Go / Rust の構成。
