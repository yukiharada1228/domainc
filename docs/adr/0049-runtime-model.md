# ADR-0049: 生成するアプリケーションの実行規則を Lean でモデル化し、証明する

- 状態: Accepted（2026-12-27 所有者が既定案を追認）
- 関連: ADR-0047（クリーンアーキテクチャの構成）、ADR-0048（Query 側）、ADR-0028（データ付き Decider、Projection）、ADR-0030（emission は not_verified）、ADR-0005（証明の信頼境界）

## 背景
これまでの証明の対象は、純粋関数（`decide` / `evolve` / `replay`、Projection）だった。`--arch clean` が生成する手順（読む → `decide` → 版を条件に追記 → Read Model を position を条件に保存）は、シナリオのテストで確かめているだけで、次のことは証明していなかった。
- 複数の処理が並行しても、保存されるイベント列は Decider の正当な履歴か（証明済みの不変条件が、ストアの中身にも成り立つか）
- Read Model は、遅れていても壊れていないか
- 古い Projection が新しいものを上書きしないか
- 更新を取りこぼしても、追いつけば最新になるか

## 決定
手順を遷移系としてモデル化し、任意の数のプロセスが任意の順序で動いたときの性質を証明する（`compiler/DomainC/Model/Runtime.lean`、名前空間 `DomainC.Runtime`）。任意の `DataDecider` と `Projection` について、一度だけ証明する。

### モデル
- **状態 `Sys`**: 1 つの集約について、保存されているイベント列（`stream`）、保存されている Read Model とその position（`rm`）、各プロセスが最後に読んだもの（イベント列の写し `known`、スナップショット `snap`）。
- **遷移 `Step`**（どれも不可分な 1 手）:
  | 手 | 内容 |
  |---|---|
  | `readStream` | イベント列を読む |
  | `append` | 写しの上で `decide` したイベントを追記する。条件: イベント列の長さが写しの長さのまま |
  | `conflict` | 長さが変わっていた。何も変えない |
  | `readSnap` | Read Model を読む |
  | `save` | 読んだスナップショットに、写しのうち未適用のイベントを適用して保存する。条件: 保存されている position が読んだときのまま |
  | `saveRefused` | position が変わっていた。何も変えない |
- **到達可能 `Reachable`**: 何も保存されていない状態から、任意のプロセスの任意の手を、任意の順序で重ねて到達する状態。
- 生成する手順の「追記した直後のイベントをそのまま適用する」経路も、「イベントストアから読み直して追いつく」経路も、`save` の特別な場合になる。

### 証明したこと（`Reachable` なすべての状態について）
| 定理 | 内容 |
|---|---|
| `reachable_inv` | 不変条件 `Inv`: イベント列は正当な履歴（`Valid`）。保存されている Read Model は、イベント列の**正当な接頭辞**の Projection。各プロセスの写しとスナップショットも同じ |
| `reachable_safe` | `step` が保つ不変条件は、どんな並行実行のあとでも、保存されたイベント列の状態（`replay`）に成り立つ。Decider について証明した安全性が、ストアの中身に引き継がれる |
| `append_decided_on_stream` | 受理されたコマンドは、保存されているイベント列全体の上で判定されている（古い写しでの判定は競合になる） |
| `Step.stream_prefix` | イベント列は追記だけで、消えたり書き換わったりしない |
| `read_model_is_projection` | Read Model は、イベント列の最初の position 件の Projection に等しい（クエリは壊れたモデルを見ない） |
| `read_model_history_valid` | その position 件は正当な履歴である（position は追記の途中を指さない）。正当な履歴の Projection についての定理が、遅れている Read Model にも成り立つ |
| `read_model_current` | position がイベント列の長さに等しければ、Read Model はイベント列全体の Projection に等しい |
| `Step.rm_position_mono` | Read Model の position は後退しない（古い Projection が新しいものを上書きしない。保存の条件はこのためにある） |
| `catch_up` | あるプロセスが、スナップショットを読み、イベント列を読み、保存する、の 3 手を他に邪魔されずに行えば、Read Model は最新になる。何回更新を取りこぼしていても同じ |

### ドメインへの具体化
汎用の定理に、ドメインの Decider と Projection を当てはめると、そのドメインの性質になる。Subscription では次を証明し、`safety` に登録した。
- `runtime_money_safe`: コマンドがどう競合しても、保存されたイベント列は金額の不変条件を満たす。
- `runtime_billing_refunded_le_charged`: 請求のクエリが読む Read Model では、遅れている間も、返金の合計が課金の合計を超えない。

利用者も、`import DomainC.Model.Runtime` して同じ形の定理を書ける。

### manifest
`generate --arch clean` のとき、上の汎用の定理を公理監査にかけ、`runtime.model.*` の義務として manifest に載せる（`--backend verified` の `backend.compile_correct` と同じ扱い）。Read Model についての定理は、Read Model を登録したエントリにだけ載せる。`--arch` なしの生成には載せない。`verification` の 4 項目は変えない。

## 主張の範囲（重要）
- 証明しているのは**モデル**についてである。生成される TypeScript / Python の層がこのモデルどおりに動くことは、証明していない（生成器がこの手順を印字するように書かれていて、シナリオのテストで確かめている、というだけ。ADR-0030 のとおり not_verified）。
- モデルが置いている前提。アダプタを自分で書くときは、これを満たす必要がある。
  - 各手は不可分である（版を条件とする追記、position を条件とする保存が、ストアの側で原子的に行われる）。
  - イベント列の版は、イベントの件数に等しい。
  - 保存したものは失われない（耐久性）。手の途中でのクラッシュは扱っていない。
- モデルにないもの: 複数の集約、複数の Read Model の間の関係、マシン間の配信（順序・重複）、Outbox、コマンドの冪等性、時間。
- `catch_up` は「邪魔されなければ最新になる」という主張で、公平性を仮定した活性（いつか必ず最新になる）は証明していない。

## 検証
- `Runtime.lean` は `sorry` を含まず、公理は許可リスト内（`propext`、`Quot.sound`）。CI の公理監査と「trusted なソースに sorry がない」検査の対象になる。
- e2e `TestCleanArchitecture`: `--arch clean` の manifest に `runtime.model.*` が proved で載ること、Read Model の定理は Read Model を登録したエントリにだけ載ること。`TestCleanArchitectureReadModelRefusals`: `--arch` なしの生成には載らないこと。
- Subscription の 2 つの定理は、検証ゲートの必須の義務になっている。

## 所有者が追認した既定案
- `runtime.model.*` を manifest の義務に載せること（モデルについての定理であって、生成物についてではない、という区別を名前と文書で示す）。
- 次の段階は、挙げた優先順位のとおりに進めた: モデルと生成物の対応の検査（ADR-0050）、クラッシュを入れたモデル（ADR-0051）、複数の Read Model と配信の順序・重複（ADR-0053）。

## 対象外（後回し）
上の「モデルにないもの」のすべて。

その後、次を扱った: クラッシュと Read Model の消失（ADR-0051）、コマンドの冪等性（ADR-0052）、複数の Read Model の間の関係と配信の順序・重複（ADR-0053）、1 手の途中の停止（ADR-0054）。複数の集約、Outbox、時間、活性は、引き続き対象外。
