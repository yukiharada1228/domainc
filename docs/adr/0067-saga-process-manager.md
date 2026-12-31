# ADR-0067: 複数の集約の連携（Saga）を、純粋なプロセスマネージャとしてモデル化し、生成する

- 状態: Accepted（2026-12-30 所有者が既定案を追認）
- 関連: ADR-0064（トリレンマへの立場。Saga をモデル化・生成の対象外とした。この ADR がそれを改める）、ADR-0066（Saga の進行役を 1 つの集約の Decider として書く。コンパイラの支援を使わない形として残す）、ADR-0018（Decider）、ADR-0028（データ付き Decider）、ADR-0030（emission は not_verified）、ADR-0047（`--arch clean`）、ADR-0049（実行規則のモデル）、ADR-0050（対応の検査）、ADR-0051（クラッシュ）、ADR-0052（コマンド ID）、ADR-0054（書き込みの原子性）、ADR-0055（Dispatcher）
- 参考: Hector Garcia-Molina, Kenneth Salem, "Sagas" (SIGMOD 1987)。Chris Richardson, "Microservices Patterns", 4 章（オーケストレーションとコレオグラフィ、補償、セマンティックロック）

## 背景
ADR-0064 は、集約をまたぐ規則を、証明の範囲の外にある利用者の責任とした。推奨した形の 1 つ「制約そのものを集約にする」では、元の集約と制約の集約の連携（片方だけ成功したときの補償）が対象外のまま残る。在庫の引当と注文の確定のように、複数の集約を順に動かし、途中で失敗したら前の手を取り消す処理は、どのドメインでも同じ形で現れる。現在は、利用者がこれを生成物の外に手で書いている。

手で書く連携には、次の誤りが入りやすい。
- 補償を出し忘れる経路がある（ある手の成功のあとで失敗したのに、取り消さない）。
- 補償のコマンドが、取り消したい集約に拒否される（補償が「必ず通る」ことを誰も確かめていない）。
- クラッシュのあとに同じコマンドを送り直して、二重に適用する。
- 同じイベントを 2 回処理して、連携の状態が進みすぎる。

ADR-0064 §1 は純粋性を譲らないと決めた。この ADR は、その立場のまま、Saga を**純粋関数として仕様に書き、その性質を Lean で証明し、駆動する層を生成する**ことを提案する。複数の集約を 1 つのトランザクションにすること（案 B や分散トランザクション）は提案しない。

## 決定
### 1. 形: オーケストレーション型のプロセスマネージャ（純粋関数）
- Saga は、集約と同じく純粋関数で書く。入力は参加する集約のイベントと、コマンドの結果である。出力は、次に送るコマンドの列である。
  ```lean
  structure Saga (S In Cmd : Type) where
    initial      : S
    react        : S → In → S × List Cmd   -- 入力を 1 つ受け取り、状態を進め、送るコマンドを返す
    terminal     : S → Bool                -- 結論が出た（完了、または断念）
    completed    : S → Bool                -- 断念せずに完了した
    replyTo      : In → Option (Cmd × Bool) -- 入力が、送ったどのコマンドの結果か（受理なら true）
    compensation : Cmd → Option Cmd        -- コマンドを取り消すコマンド
  ```
  後ろの 3 つは段階 1 で加えた（「段階 1 の実装」）。
- `In` は、利用者が参加する集約ごとに組み立てる variant である。参加する集約のイベント、送ったコマンドの拒否（ドメインのエラーつき）、外から来る事実（期限切れなど）の 3 種類を含む。
- `Cmd` は、宛先の集約とそのコマンドの組を variant で表したものである（例: `| inventory (c : Inventory.Command) | order (c : Order.Command)`）。
- **時間はモデルに入れない**。期限切れは、呼び出し側が `In` の値として渡す（ADR-0064 §1 の「外部の事実はコマンドの値として渡す」と同じ形）。
- **コレオグラフィ（各集約がイベントに反応して次の集約を動かす）は採らない**。連携の規則が参加する集約に散らばり、1 つの仕様として証明できないからである。

### 2. Saga の状態は、自分のイベント列として保存する
- Saga のインスタンスは、受け取った入力の列を自分のストリーム（`saga:<名前>:<ID>`）に追記する。状態は、その列を `react` で畳み込んで得る。集約と同じイベントストアのポートを使い、版を条件とする追記（ADR-0049）で並行を制御する。
- 入力を記録するときは、その入力の出どころ（参加する集約のストリームと版、またはコマンド ID と結果）を ID として記録する。ADR-0052 のコマンド ID と同じ仕組みで、**同じ入力は高々 1 回だけ状態を進める**。
- 送るコマンドの ID は、`<Saga の ID>/<入力の番号>/<出力の番号>` のように**決定的に作る**。クラッシュのあとに同じ入力から作り直したコマンドは同じ ID になり、宛先の集約で重複として拒否される（ADR-0052）。

### 3. 仕様に書いて証明する性質（ドメインごと。`safety` に登録する）
利用者が Saga の仕様について証明し、manifest の義務にする。domainc は、定型の証明を助けるタクティクと補題を用意する。
| 義務 | 内容 |
|---|---|
| `saga.terminates` | どの到達可能な状態からも、有限個の入力で `terminal` に達しうる（行き止まりがない）。状態が有限なら、探索（ADR-0019）で確かめられる |
| `saga.compensates` | ある手が成功したあとに失敗した経路では、`terminal` に達するまでに、その手を取り消すコマンドが必ず出ている |
| `saga.compensation_accepted` | 補償のコマンドは、取り消したい手が成功したあとの、宛先の集約のどの到達可能な状態でも `decide` に受理される。**参加する集約の仕様を使って証明する**ので、Saga と集約の仕様の食い違いを見つけられる |
| `saga.net_effect`（任意） | 補償で終わったとき、参加する集約の状態についての利用者の性質（例: 引当の合計が元に戻る） |

### 4. 実行規則のモデル（`DomainC.Runtime`）
複数の集約を初めてモデルに入れる。範囲は Saga の駆動に必要な分に限る。
- **状態 `SSys`**: 参加する集約ごとのイベント列と追記の記録（ADR-0052 の `ISys`）、Saga のイベント列と入力の記録、各プロセスの写し。
- **遷移**: 集約ごとの手（ADR-0049〜0054 の手）、Saga の手（入力を読む、条件つきで記録する、コマンドを決定的な ID で送る）、クラッシュ。
- 証明する定理（案）:
  | 定理 | 内容 |
  |---|---|
  | `saga_participant_safe` | Saga がどう動いても、各集約のイベント列は、その集約の `step` が保つ不変条件を満たす（Saga は `decide` を通してしか集約を変えない） |
  | `saga_input_once` | 同じ入力は、Saga の状態を高々 1 回だけ進める |
  | `saga_command_once` | Saga が送るコマンドは、何回送り直しても、クラッシュのあとでも、宛先で高々 1 回だけ適用される |
  | `saga_state_is_fold` | Saga の状態は、記録された入力の列の `react` による畳み込みに等しい |
  | `saga_catch_up` | 駆動するプロセスが邪魔されずに入力を読み尽くし、送るべきコマンドを送り終えれば、Saga の状態は参加する集約のイベント列に追いつく（`catch_up` と同じ形の主張で、活性ではない） |

  段階 2 で実装した。定めた形と加えた定理は「段階 2 の実装」にある。

### 5. 生成する層（`--arch clean`、TypeScript と Python）
| ファイル | 内容 |
|---|---|
| `domain/sagas/<名前>` | `react` などの純粋関数（集約と同じ生成器で出力する） |
| `application/sagas/<名前>_runner` | 1 巡（`runOnce` / `run_once`）で、イベントストアの `changesSince`（ADR-0055）から参加する集約の追記を読み、該当する Saga のインスタンスに入力として記録し、出力のコマンドを決定的な ID で各集約のユースケースに送る。コマンドの結果（受理・拒否・重複・競合）を入力に戻す |
| `main` | `createSagaRunner` / `create_saga_runner` |

- 巡回の予定は生成しない（ADR-0055 と同じ）。呼び出し側が `runOnce` を呼ぶ。
- 競合（版の不一致）は入力にせず、次の巡回でやり直す。重複は、最初の試行の結果を入力にする（ADR-0052 で返るイベントを使う）。
- **インスタンスとイベントの対応づけ**（相関）は、コマンドに付けた Saga の ID をイベントストアが追記と一緒に記録する形にする（ポートの省略可能な拡張。「所有者が追認した既定案」）。
- 生成した層は not_verified である（ADR-0030）。対応の検査（ADR-0050）のトレースに Saga の巡回を加えて、TypeScript と Python がモデルどおりに動くことを検査する。

### 6. 段階
1. 仕様の形（`Saga`）、義務（§3）、例（`examples/` に在庫の引当と注文の Saga）。生成はしない。
2. 実行規則のモデルと定理（§4）。
3. 生成する層、ポートの拡張、対応の検査（§5）。規模が大きいので、次の 3 つに分けて進める（段階 3 の着手時に決めた）。
   - 3a: 参加する集約の側。Saga のコマンドの拒否を ID つきで記録する（段階 2 で決めたポートの拡張）。
   - 3b: Saga を駆動する層の生成（`[[saga]]` の登録、Saga の純粋関数、ポート、`runOnce`、manifest の `saga.*`）。
   - 3c: 参加する集約のイベントを相関で Saga に届けること、Saga のストアの SQLite のアダプタ。
   - 3d: プロジェクト側の `[[saga]]`、生成した層とモデルの対応の検査（トレース）。3c の着手時に、3c を 2 つに分けた。
4. 対応の検査を広げる（段階 3 の完了後に加えた）。段階 3d の主張の範囲に残った 3 つの穴を埋める: SQLite の Saga のストアとチェックポイントもトレースで照合する、`deliver` をトレースに入れる、結果を待つコマンドが同時に 2 つ以上ある例を加えて送る順序を見えるようにする。期限（タイムアウト）は、案と既定案を書くところまでとする。
5. 期限を案 B（タイマーという参加する集約）で実装する（段階 4 の追認後に加えた）。タイマーの例、Checkout の期限の予約と取り消し、2 つの feed（参加する集約とタイマー）を別々のチェックポイントで配達すること、返信と期限切れの競合をトレースに入れる。Saga のモデルと既存の定理は変えない。
6. 対応の検査を、参加する集約の生成したイベントストアまで広げる（段階 5 の追認後に加えた）。トレースの追記を、生成したイベントストア（メモリ上・SQLite）への相関つきの追記として実行し、`deliver` にその `sagaChangesSince` を読ませる。Saga のモデルと既存の定理は変えない。
7. SQLite への同時書き込みの競合を、実際に並行して動かすストレステストで検査し、この ADR を締めくくる（段階 6 の追認後に加えた）。乱数による検査であって、証明でも網羅でもない。
各段階で ADR を改訂し、所有者の追認を受けてから次へ進む。

段階 1〜7 は、段階 7 の実装をもって終わった（2027-01-01）。これより先は、下の「残る課題」を、利用例が集まってから別に決める。

## 段階 1 の実装（2026-12-30。同日、所有者が追認）
### 加えたもの
| ファイル | 内容 |
|---|---|
| `compiler/DomainC/Model/Saga.lean` | `Saga`、駆動する層が知っている構成 `Saga.Config`（状態、結果が未着のコマンド、送ったコマンド、受理されたコマンド）、届けてよい入力 `Admissible`、`feed`、`Runs`、`Reachable`、義務の命題 `Saga.Terminates`・`Saga.Compensates`・`DataDecider.CompensationAccepted`、補題 `Saga.Reachable.induct`・`DataDecider.compensationAccepted_of` |
| `examples/fulfillment/Fulfillment.lean` | 注文が提出されたら在庫を引き当て（Inventory）、注文を承認する（Order）Saga。引当が拒否されるか期限が切れたら注文を取り消し、承認が拒否されたら引当を戻す |
| `compiler/Registry.lean` | エントリ `Domain.Fulfillment`（`safety` だけ。IR は登録しない） |

### 義務の定め方（§3 を具体化したもの）
- **到達可能な構成**: 開始の構成から、届けてよい入力を任意の順に重ねて到達する構成。結果の入力は、送って結果が未着のコマンドについてだけ届けてよい（1 つのコマンドに結果は高々 1 回）。参加する集約のイベントと外から来る事実は、いつ届けてもよい。したがって、期限切れのあとに届いた結果、断念したあとに届いた受理も含む。
- `saga.terminates` = `Saga.Terminates`: 到達可能などの構成からも、届けてよい入力の列で `terminal` の状態に達しうる。
- `saga.compensates` = `Saga.Compensates`: 到達可能な構成で、`terminal` かつ `completed` でないなら、受理されたコマンドのうち `compensation` を持つものは、すべてその取り消しのコマンドを送っている。§3 の「`terminal` に達するまでに」を「断念した状態にある限りいつでも」と強めた。断念したあとに受理が届いた場合も、そのときに取り消しを送らなければならない。
- `saga.compensation_accepted` = `D.CompensationAccepted fwd comp Allowed`（参加する集約とコマンドごと）: 正当な履歴の上で `fwd` が受理されたあと、ほかの処理が `Allowed` を満たすコマンドだけを受理されて追記したなら、`comp` は受理される。§3 の「どの到達可能な状態でも」は、一般には成り立たない（例: 引当のあとに、ほかの処理がその注文を出荷すると、引当は戻せない）。そこで、干渉についての前提 `Allowed` を義務の中に明示した。この前提を Saga の設計で守るのは利用者である（セマンティックロック）。
- `saga.net_effect` は、一般の形を定めない（利用者の定理）。例では書いていない。

### 例で証明したこと（`Domain.Fulfillment`）
| 定理 | 内容 |
|---|---|
| `compensates` | `saga.compensates`。期限切れのあとに届いた引当も戻す |
| `terminates` | `saga.terminates` |
| `release_accepted` | `saga.compensation_accepted`。引当（`reserve o sku q`）が受理されたあと、ほかの処理がその注文を戻さず出荷しない限り（`NotTouching o`）、`release o` は受理される。Inventory の `decide` と `evolve` から証明した |
| `compensation_reserve` | Saga の `compensation` が、引当に対して、その注文の `release` を返すこと（`release_accepted` と Saga をつなぐ） |
| `naive_misses_late_reservation` | 期限切れのあとに届いた引当を無視する Saga（`react` の最後の場合を除いたもの）は、`saga.compensates` を満たさない。義務がこの種の誤りを見つけることを示す |

公理は許可リスト内（`propext`、`Quot.sound`、`Classical.choice`）。`scripts/check.sh` の段 8 で `domainc check --entry Domain.Fulfillment` を実行する。

### 段階 1 でしていないこと
- manifest の義務の名前は、`safety` に登録したほかの定理と同じ `safety.Domain.Fulfillment.*` である。`saga.*` の名前で載せること、`saga.compensation_accepted` を必須にすることは、`[[saga]]` の登録（段階 3）で行う。
- Saga からは何も生成しない。`generate --entry Domain.Fulfillment` は manifest だけを出力する。
- 結果の入力は、受理か拒否かだけを持つ（`Bool`）。§1 の「拒否（ドメインのエラーつき）」は、駆動する層が入力を組み立てる段階 3 で、`In` の形とあわせて決める。
- 状態が有限な Saga について、`saga.terminates` を探索（ADR-0019）で確かめること。例では手で証明した。

## 段階 2 の実装（2026-12-30。同日、所有者が追認）
### 加えたもの
| ファイル | 内容 |
|---|---|
| `compiler/DomainC/Model/SagaRuntime.lean` | Saga を駆動するモデル（`SSys`・`SStep`・`SReachable`）と定理。名前空間は `DomainC.Runtime` |
| `compiler/DomainC/Worker.lean` | `runtime.saga.*` の義務。エントリの `saga := true` で監査する |
| `examples/fulfillment/Fulfillment.lean` | `runtime_compensates`（駆動のされ方によらず、保存された Saga が `saga.compensates` を満たす） |

### モデル（§4 を具体化したもの）
- **状態 `SSys`**: 参加する集約ごとの追記の記録（ADR-0052 の `log` と同じ形。Saga のコマンドは ID つき、ほかの処理の追記は ID なし）、参加する集約ごとの**拒否した Saga のコマンドの ID**、Saga の入力の列（ID つき）、駆動するプロセスごとの写し。参加する集約は `a : A` で、それぞれ別の型の Decider を持ってよい（`D : (a : A) → DataDecider (S a) (C a) (E a) (Ev a)`）。Saga のコマンドは `route : Cmd → (a : A) × C a` で宛先とそのコマンドに分ける。
- **ID**: コマンドの ID は、それを出した入力の位置と、その入力が出したコマンドの中の位置（`CmdId = Nat × Nat`。§2 の決定的な ID）。入力の ID は、コマンドの結果なら `reply cid`、それ以外（外から来る事実、参加する集約のイベント）は利用者の `fact f`。
- **遷移 `SStep`**:
  | 手 | 内容 |
  |---|---|
  | `other` | ほかの処理が、参加する集約に追記する（その集約の `decide` で受理されたもの） |
  | `read` / `crash` | 駆動するプロセスが Saga の入力の列を読む／何も持たずに起動し直す |
  | `recordFact` | 結果でない入力を記録する。条件: 写しが入力の列全体であること（版の条件）、その ID が記録されていないこと |
  | `accept` / `refuse` | 写しが出したコマンドを送る。参加する集約は、その ID が記録されていなければ判定し、受理ならイベントと ID を、拒否なら ID を、同じ不可分な書き込みで記録する。記録済みなら何もしない |
  | `recordReply` | 結果を記録する。条件: `recordFact` と同じ。加えて、参加する集約がその ID を受理として記録していれば「受理」、拒否として記録していれば「拒否」 |
- 参加する集約の「読む・判定する・追記する」は 1 手とした。ADR-0049 の `append_decided_on_stream` により、受理された追記はイベント列全体の上で判定されているからである。

### 証明したこと（`SReachable` なすべての状態について。`runtime.saga.*`）
| 定理 | 内容 |
|---|---|
| `saga_participant_safe` | 参加する集約のイベント列は正当な履歴で、その集約の `step` が保つ不変条件を満たす（§4 の `saga_participant_safe`） |
| `saga_command_once` | Saga のコマンドは、何回・どのプロセスから送り直しても、クラッシュのあとでも、高々 1 回だけ適用されるか、高々 1 回だけ拒否される。両方にはならない |
| `saga_commands_from_spec` | 参加する集約が適用・拒否した Saga のコマンドは、保存された入力に `react` が出した、その集約宛てのコマンドである |
| `saga_input_once` | 入力の ID は高々 1 回だけ記録される |
| `saga_state_is_fold` | プロセスの写しは保存された入力の接頭辞で、プロセスが使う状態はその畳み込み、送るコマンドは保存された入力が出したもの |
| `saga_log_reachable` | 保存された入力を順に与えた構成は、段階 1 の `Saga.Reachable` である |
| `saga_compensates_stored` | 段階 1 の `saga.compensates` が、保存された Saga に成り立つ |
| `saga_replies_truthful` | 記録された結果は、「受理」なら参加する集約が受理として記録しているときに限り、「拒否」なら拒否として記録しているときに限る。その後も変わらない |
| `saga_catch_up` | 駆動するプロセスが、Saga の入力の列を読み、出されたコマンドを順に送って結果を記録すれば、邪魔されない限り、その時点で出されていたすべてのコマンドの結果が記録される（活性ではない） |
| `refusal_not_stable` | 反例: 拒否されたコマンドが、ほかの処理の追記のあとで受理されることがある |

§4 の `saga_input_once`・`saga_command_once`・`saga_state_is_fold`・`saga_catch_up` は上のとおり。`saga_log_reachable`・`saga_compensates_stored`・`saga_commands_from_spec`・`saga_replies_truthful`・`refusal_not_stable` を加えた。公理は許可リスト内（`propext`、`Quot.sound`、`Classical.choice`）。

### 決めたこと（所有者の確認を求める）
- **参加する集約は、Saga のコマンドの拒否も ID つきで記録する**。ADR-0052 は「拒否されたコマンドは記録しない」とした（拒否は何も変えないので「高々 1 回」が保たれる）。しかし Saga では、結果として「拒否」を記録したあとで、古い写しを持つプロセスが同じコマンドを送り直すと、状態が変わっていれば受理されうる（`refusal_not_stable`）。すると Saga は、効果のあったコマンドを拒否されたものとして扱い、補償を出さない。拒否を記録すれば、記録済みの ID は二度と判定されず、`saga_replies_truthful` が成り立つ。段階 3 では、イベントストアのポートに、拒否の記録（省略可能）を加える。Saga でないコマンドの扱い（ADR-0052）は変えない。
- 結果を記録するのは、参加する集約がその ID を記録したあとだけとした（送った結果を待たずに「拒否」と推測して記録しない）。

### 段階 2 でしていないこと
- 複数の Saga のインスタンス。モデルは 1 つのインスタンスで、ほかのインスタンスのコマンドは「ほかの処理の追記」に含まれる。コマンドの ID にインスタンスの ID を含めること（段階 3）が前提である。
- 参加する集約のイベントが Saga に届くこと。事実の入力は、結果でない限り、いつ・どんな値でも記録できるとした（届かない・遅れる・順序が入れ替わる場合を含む）。ID が重複しない限り、どれも上の定理を壊さない。
- Fulfillment の参加する集約（Inventory、Order）を具体的に当てはめた定理。`runtime_compensates` は、どんな参加する集約と `route` についても成り立つ形で示した。
- 生成と、モデルとの対応の検査（段階 3）。

## 段階 3a の実装（2026-12-30。2026-12-31 に所有者が追認）: 拒否の記録
参加する集約の生成した層（`--arch clean`、TypeScript と Python）に、Saga のコマンドの拒否を ID つきで記録する機能を、**要求したときだけ**働く形で加えた。要求しないコマンドの動作は変えない（ADR-0052 のまま）。

| 対象 | 変更 |
|---|---|
| リクエスト | 省略できるフラグ `recordRefusal`（真偽値）。真のときはコマンド ID が要る（なければ `invalid`）。名前は、ドメインのフィールドと衝突すれば `domaincRecordRefusal` にする |
| イベントストアのポート | 省略できる `refuse(aggregateId, expectedVersion, commandId)` / `refuse(aggregate_id, expected_version, command_id)` と `isRefused` / `is_refused`。`refuse` は、版の確認と拒否の記録を同じ不可分な書き込みで行い、記録済みの ID（適用済み、拒否済み）を拒否する。拒否として記録された ID の `append` は、`{ ok: false, refused: true }` / `Refused` を返し、何も追記しない |
| コマンドの処理 | ID があれば、適用済みなら `duplicate`、拒否済みなら新しい結果 `duplicateRejected` を返し、判定しない。`recordRefusal` が真で判定が拒否なら、`refuse` で記録し、`rejected` に `recorded: true` を付けて返す（記録の前に版が変わっていれば `conflict`）。`recordRefusal` が真なのに `refuse` / `isRefused` のないストアでは、例外を送出する |
| メモリ上・SQLite のストア | 拒否の記録を実装した。SQLite には表 `domainc_refusals` を加えた（以前の版のデータベースファイルを開くと、表が加わる） |
| アダプタの検査の道具（ADR-0056） | 検査 `eventStore.refusals`（`refuse` のないストアでは飛ばす） |

- 段階 2 のモデルの `accept` / `refuse` は、記録済みの ID を判定しない。生成した層は、判定の前に `findCommand` と `isRefused` で確かめ、確かめてから書くまでの間に記録された場合は、`refuse` / `append` が記録済みとして拒否する。
- 検証: e2e `TestCleanArchitecture`（Subscription のシナリオに、拒否の記録、拒否済みの送り直し、フラグのない送り直し、不正なフラグを加えた。TypeScript の 2 つのバックエンドと Python で同じ結果）、`TestRuntimeConformance`（メモリ上のストアが `eventStore.refusals` に合格する）、`TestSqliteAdapters`（SQLite のストアが合格する。拒否を記録しない変異を検出する。以前の版のファイルに表が加わる）、`mypy --strict`。

## 段階 3b の実装（2026-12-30。2026-12-31 に所有者が追認）: Saga を駆動する層の生成
`saga := true` のエントリを `generate --arch clean` で生成すると、Saga の純粋関数をドメイン層に置き、その外側に、段階 2 のモデルに沿って Saga を駆動する層を生成する（TypeScript と Python）。

| 層 | ファイル | 内容 |
|---|---|---|
| domain | `domain/<stem>` | Saga の純粋関数（`--arch` なしの出力と同じ） |
| application | `application/saga_runner` | `view`（保存された入力の `react` による畳み込み。状態、`terminal`、`completed`、出したコマンド、結果の未着のコマンド）、`SagaRunner`（`recordFact` / `record_fact`、`runOnce` / `run_once`） |
| | `application/ports/saga_store` | Saga の入力のストアのポート。`record` は、版と入力の ID の確認と記録を同じ不可分な書き込みで行う |
| | `application/ports/command_gateway` | コマンドを参加する集約に届けるポート。答えは `accepted`（ID が適用として記録された）・`refused`（拒否として記録された）・`retry`（記録が分からない） |
| adapters | `adapters/gateways/in_memory_saga_store`、`adapters/plain_json`、`adapters/schema` | メモリ上のストア、状態・入力・コマンドのプレーンな JSON の記述子 |
| main | `main` | `createSagaRunner` / `create_saga_runner` |

- **エントリが持つべき IR の定義**: `initial`、`react`、`terminal`、`completed`、`replyTo`、`reply`（コマンドの結果を表す入力を作る `Cmd → Bool → In`）。型が合わなければ `E_ARCH` で拒否する。例の `react` は、IR に下ろせる形（`Bool` へのパターンマッチを `if` にした入れ子の `match`）に書き直した。証明はそのまま通る。
- **モデルとの対応**: 入力の ID は `fact:<id>`（事実）と `reply:<入力の位置>/<出力の位置>`（結果）。コマンドの ID は `<Saga の ID>/<入力の位置>/<出力の位置>`（段階 2 の `CmdId`）。`runOnce` は、結果の未着のコマンドを順に送り、ゲートウェイが `accepted` / `refused` と答えたときだけ、読んだ版を条件に結果を記録する（モデルの `accept` / `refuse` のあとの `recordReply`）。`retry` なら何も記録せずに止まる。記録が版の不一致や ID の重複で拒否されたら、読み直して続ける。`recordFact` は、結果を表す入力（`replyTo` が None でないもの）を拒否する（モデルの `recordFact` の条件）。
- **manifest**: エントリの `sagaObligations` に登録した定理を、その ID（`saga.terminates`、`saga.compensates`、`saga.compensation_accepted.<名前>`、任意の `saga.net_effect.<名前>`）で載せる。最初の 3 種がない Saga は `E_SAGA_OBLIGATIONS` で検証に失敗する（「所有者が追認した既定案」の必須化）。Saga には集約の実行規則の定理（`runtime.model.*`）を載せず、`runtime.saga.*` を載せる。
- 検証: e2e `TestSagaRunner`（TypeScript の 2 つのバックエンドと Python で、事実の記録と重複、2 つのコマンドの受理で完了、`retry`、期限切れのあとに届いた引当とその戻し、拒否と取り消し、参加する集約が記録したあとのクラッシュと同じ ID での送り直し、結果を事実として記録する誤り、不正な入力のシナリオが、記録した結果と一致する。strict な tsc、依存の向き、manifest の義務）、`TestPythonLayersStrictTypes`（`mypy --strict`、Python 3.9 を含む）。

### 段階 3b でしていないこと（3c、3d）
- 参加する集約のイベントを `changesSince` と相関で Saga に届けること。いまは、利用者が `recordFact` で事実を記録する（例: 注文の提出を受けた処理が、`order-<ID>` を ID にして記録する）。→ 3c
- プロジェクト側の `[[saga]]`。組み込みのエントリ（`compiler/Registry.lean`）だけが Saga になれる。→ 3d
- Saga のストアの SQLite のアダプタ（→ 3c）、生成した層とモデルのトレースによる対応の検査（→ 3d）。

## 段階 3c の実装（2026-12-30。2026-12-31 に所有者が追認）: 相関とイベントの配達、SQLite の Saga のストア
相関は「所有者が追認した既定案」の案 A のとおり、参加する集約のイベントストアが、追記と一緒に Saga の ID を記録する形にした。

| 対象 | 変更 |
|---|---|
| 参加する集約のリクエスト | 省略できるフィールド `sagaId`（空でない文字列）。名前は、ドメインのフィールドと衝突すれば `domaincSagaId` にする。コマンド ID は要らない（Saga を始めるイベントは、Saga のコマンドから生じるとは限らない） |
| 参加する集約のイベントストアのポート | `append` の省略できる 5 番目の引数 `sagaId` / キーワード引数 `saga_id`（追記と同じ不可分な書き込みで記録する）。省略できる `sagaChangesSince(sequence)` / `saga_changes_since`: Saga の ID つきで記録された追記を、`changesSince` と同じ通し番号の順に、Saga の ID、追記の前の版、イベントとともに返す。Saga の ID つきのリクエストは、`sagaChangesSince` のないストアでは例外を送出する（記録されない相関は、Saga に何も届けない） |
| メモリ上・SQLite のストア | 相関を実装した。SQLite には表 `domainc_saga_appends`（追記の通し番号と Saga の ID）を加えた。`domainc_appends` に列を足さないので、以前の版のデータベースファイルを開くと表が加わるだけである |
| アダプタの検査の道具（ADR-0056） | 検査 `eventStore.sagaIds`（`sagaChangesSince` のないストアでは飛ばす） |
| Saga を駆動する層 | `deliver(feed, source, translate)` / `deliver`。参加する集約 `feed` の `sagaChangesSince` を、その `feed` のチェックポイントから読み、各イベントを利用者の `translate`（イベント → 入力、または入力なし）で入力にし、追記と一緒に記録された Saga のインスタンスに、事実 `<feed>/<集約の ID>/<イベントの版>` として記録する。ポート `participant_feed`（`--arch clean` の層のイベントストアがそのまま当てはまる形）と `checkpoint_store` を加えた |
| Saga のストア | SQLite のアダプタ（表 `domainc_saga_inputs`。版と入力の ID の確認と記録を 1 つのトランザクションで行う）と、`deliver` のチェックポイントの SQLite のアダプタ（ADR-0057 の表 `domainc_checkpoints`）。`sqliteSagaStores(db)` / `sqlite_saga_stores(connection)` は、参加する集約の表も作る（1 つのファイルに両方を置ける） |

- **モデルとの対応**: 配達は、段階 2 のモデルの `recordFact` だけを使う。事実の ID は、参加する集約・集約・イベントの版から決まるので、同じイベントを何度読んでも（クラッシュのあと、チェックポイントを失ったあと、ほかの駆動するプロセスが読んだあと）、記録されるのは高々 1 回である（`saga_input_once`）。モデルは事実がいつ・どんな値で届いてもよいとしているので、`translate` が利用者のコードであっても、段階 2 の定理はそのまま当てはまる。`translate` が結果を表す入力を返すと、`recordFact` が拒否する（チェックポイントはその追記の前で止まる）。
- **何を届けるか**は利用者が決める。参加する集約のイベントの型は Saga の仕様の外にあり、`translate` は検証しない。例の Fulfillment では、注文のイベントがデータを持たないため（ADR-0067 段階 1）、注文の提出を届けるには、提出のリクエストに `sagaId` を付け、`translate` で注文の内容を補う。
- **配達の順序**: 1 つの参加する集約の中では、`sagaChangesSince` の通し番号の順に届く。参加する集約をまたぐ順序は保証しない（モデルどおり、入力はどの順に届いてもよい）。
- 検証: e2e `TestCleanArchitecture`（Subscription のシナリオに、`sagaId` つきの受理、送り直し、`sagaId` のない追記、不正な `sagaId`、相関の一覧を加えた。TypeScript の 2 つのバックエンドと Python で同じ結果）、`TestRuntimeConformance`・`TestSqliteAdapters`（`eventStore.sagaIds` に合格する。相関を記録しない変異を検出する。以前の版のファイルに表が加わる）、`TestSagaRunner`（配達、読み直し、チェックポイントの喪失、結果への変換の拒否、不正な `feed` の名前を加え、メモリ上と SQLite のストアの両方で、TypeScript と Python が同じ結果を返す。SQLite では途中でファイルを開き直す）、`mypy --strict`。

### 段階 3c でしていないこと（3d）
- プロジェクト側の `[[saga]]`。
- 生成した層とモデルのトレースによる対応の検査。`testgen --runtime` は Saga を拒否する。

## 段階 3d の実装（2026-12-30。2026-12-31 に所有者が追認）: プロジェクト側の `[[saga]]`、トレースによる対応の検査
### プロジェクト側の `[[saga]]`
| 対象 | 変更 |
|---|---|
| `domainc.toml` | 表 `[[saga]]`。キーは `name`・`module`・`source`・`safety`・`ir_decls` と、義務の `terminates`・`compensates`（定理の名前）、`compensation_accepted`・`net_effect`（名前と定理の組の配列）。最初の 3 種のどれかが欠ける、組が奇数、名前が重複するなどは、Lean のコードを動かす前に設定のエラーにする。`[[domain]]` と同じ名前空間で、ファイルの順に並ぶ（Saga が import する参加する集約を先に書く。ADR-0033 と同じ許可 `[trust]` を要する） |
| CLI → ワーカー | プロジェクトのエントリに `saga` と `sagaObligations`（義務の ID と定理の組）を加えた。ワーカーは組み込みのエントリと同じく `saga := true` として扱う |

### トレースによる対応の検査（ADR-0050 と同じ方法）
| 対象 | 内容 |
|---|---|
| `compiler/DomainC/Model/SagaRuntime.lean`（末尾） | モデルの 1 手を行う関数 `sexec`（条件が成り立たなければ何もせず、その理由を返す）。`sexec_sound`: `sexec` の結果は `SStep` の 1 手か、何も変えない。`sexecAll_reachable`: `sexec` を重ねて得られる状態はすべて `SReachable`（段階 2 の定理が成り立つ）。manifest に `runtime.saga.exec_sound`・`runtime.saga.exec_reachable` として載る |
| `compiler/DomainC/SagaGen.lean` | `testgen --runtime` が Saga について出力する `<stem>.saga.fixtures.json`。`sexec` を、エントリの IR の定義（`initial`・`react`・`terminal`・`completed`・`replyTo`・`reply`）を評価器で動かした Saga の上で実行する。参加する集約は、自分の履歴とコマンドから擬似乱数で受理・拒否を決める Decider 1 つ（段階 2 の定理はどの Decider についても成り立つ） |
| 手の並び | 生成した層の呼び出しの単位でまとめる。`recordFact`（読む → 事実を記録）、`runOnce`（読む → 結果の未着のコマンドを順に、送る → 読んだ版を条件に結果を記録、拒否されたら読み直す）。送ったコマンドは、受理・拒否のほか、`retry`（参加する集約に届かない）、クラッシュ（参加する集約が記録したあと）、割り込み（結果を記録する前に、もう一方のプロセスが、その結果を記録して次の送信で `retry` になる巡回を行う）になる。ほかの処理による参加する集約への追記も混ぜる。2 つのプロセス、48 本、各 24 手 |
| 記録するもの | 各手のあとの Saga のストア（入力の ID と入力、版）、状態、`terminal`・`completed`、結果の未着のコマンド。各送信の、コマンド ID・コマンド・答え。呼び出しの結果。各事象の回数 |
| `tests/differential/saga_conformance.mjs` / `.py` | 2 つの `SagaRunner` が 1 つのメモリ上のストアを共有し、トレースどおりに答えるゲートウェイ（送られたコマンドと ID がモデルと同じことを確かめる）で各手を実行し、ストアの中身を照合する |

- 検証: e2e `TestSagaRunner`（Fulfillment の TypeScript の 2 つのバックエンドと Python が、すべてのトレースでモデルと一致する。トレースが、事実の記録と重複、受理、拒否、`retry`、クラッシュ、割り込み、結果の記録の成功と重複、ほかの処理の追記の受理と拒否を含む。コマンド ID の並びを変える、記録を拒否されたあと読み直さない、結果をすべて受理として記録する、の 3 つの変異を両言語で検出する）、`TestProjectSaga`（Fulfillment の仕様をプロジェクト側の `[[saga]]` として登録し、義務が `saga.*` の ID で証明され、駆動の層が生成され、トレースと一致する。`compensation_accepted` のない `[[saga]]` は設定のエラー）、`internal/config` の単体テスト。
- **主張の範囲**: ADR-0050 と同じく、検査であって証明ではない。照合しているのはメモリ上のストアの中身で、自分で書いたストアのアダプタは対象外（SQLite のアダプタは段階 3c のシナリオで確かめている）。Fulfillment では同時に結果の未着のコマンドが高々 1 つなので、送る順序の誤りはこの例のトレースでは見えない。`deliver`（参加する集約のイベントの配達）は `recordFact` の繰り返しで、トレースには含めていない。

段階 3 はこれで終わる。

## 段階 4 の実装（2026-12-31。同日、所有者が追認）: 対応の検査を広げる
### 加えたもの
| 対象 | 内容 |
|---|---|
| `examples/checkout/Payment.lean` | 参加する集約 Payment（与信枠の中で注文の金額を仮押さえし、確定するか取り消す）。`hold`・`cancelHold`・`capture` |
| `examples/checkout/Checkout.lean` | 注文が出されたら、在庫の引当（Inventory）と決済の仮押さえ（Payment）を**同時に**出す Saga。両方受理されたら完了。片方が拒否されるか、先に期限が切れたら断念し、受理された方を取り消す（引当は `release`、仮押さえは `cancelHold`）。断念したあとに届いた受理も取り消す |
| `compiler/Registry.lean` | エントリ `Domain.Checkout`（`saga := true`）。`scripts/check.sh` の段 8 で `domainc check --entry Domain.Checkout` を実行する |
| `compiler/DomainC/SagaGen.lean` | トレースの手に、参加する集約の追記（`emit`）と `deliver` を加えた（下記） |
| `tests/differential/saga_conformance.mjs` / `.py` | 引数 `sqlite` で、SQLite の Saga のストアとチェックポイントの上で再生する（プロセスごとに別の接続で、同じファイルを共有する）。`emit` と `deliver` を実行する。各手のあとに、Saga のストアに同じ入力の ID が 2 回記録されていないことを確かめる |

### 例で証明したこと（`Domain.Checkout`）
| 定理 | 内容 |
|---|---|
| `compensates` | `saga.compensates`。断念したら、受理された引当を戻し、受理された仮押さえを取り消す。断念のあとに届いた受理も |
| `terminates` | `saga.terminates` |
| `release_accepted` | `saga.compensation_accepted.release`。Fulfillment と同じ参加する集約・同じ証明（`Fulfillment.release_accepted`） |
| `cancelHold_accepted` | `saga.compensation_accepted.cancel_hold`。仮押さえが受理されたあと、ほかの処理がその注文の仮押さえを取り消さず確定しない限り（`NotSettling o`）、`cancelHold o` は受理される。Payment の `decide` と `evolve` から証明した |
| `runtime_compensates` | 駆動のモデルで、保存された Saga に `saga.compensates` が成り立つ（段階 2 の `saga_compensates_stored` の適用） |

### `deliver` をトレースに入れる
- **モデル側**: `deliver` は段階 2 のモデルの `recordFact`（読む → 記録）の繰り返しである（段階 3c）。トレースの生成器は、参加する集約の相関つきの追記の列（feed）とチェックポイントを持ち、`deliver` の 1 回を、チェックポイントより後の追記の各イベントについて `recordFact` を行い、追記ごとにチェックポイントを進める手として実行する。事実の ID は `<feed>/<集約の ID>/<イベントの版>`。
- **手**: `emit`（追記。1 つか 2 つのイベント。イベントは Saga の入力か、`translate` が何も返さないもの。1 割は別の Saga のインスタンス宛て）、`deliver`（ふつうに。チェックポイントを失ってから。ある追記で止まる＝クラッシュ。もう一方のプロセスが、feed を読んでから記録するまでの間にすべてを配達する＝並行の配達）。2 つのプロセスは同じチェックポイントを使う（メモリ上では同じストア、SQLite では同じファイル）。
- **照合**: `deliver` の結果（読んだ追記の数、記録した数、チェックポイント、入力を得たインスタンス）と、各手のあとの Saga のストアの中身。読み直し・クラッシュのあと・並行の配達で、同じイベントが 2 回記録されないこと。

### 検証
- e2e `TestSagaRunner`（Fulfillment。トレースを、TypeScript の 2 つのバックエンドと Python で、メモリ上と SQLite の両方で再生する。トレースが、追記・配達の記録と重複・チェックポイントの喪失・クラッシュ・並行の配達を含む。段階 3d の 3 つの変異を、両言語で検出する）。
- e2e `TestSagaTwoInFlight`（Checkout。義務が `saga.*` の ID で証明され、駆動する層が生成され、トレースのどこかで結果の未着のコマンドが 2 つある。同じ 5 通りの再生で、すべてのトレースがモデルと一致する。**最後の未着のコマンドから送る**変異を両言語で検出する。ほかに、追記の中のイベントの番号を取り違える `deliver`（TypeScript はメモリ上、Python は SQLite で検出）と、チェックポイントを進めない SQLite のチェックポイントのストア（両言語）を検出する）。
- e2e `TestProjectSaga`（プロジェクト側の `[[saga]]` のトレースを、メモリ上と SQLite の両方で再生する）。`TestPythonLayersStrictTypes` に Checkout の層を加えた（`mypy --strict`）。

### 主張の範囲
- ADR-0050 と同じく、生成した層とアダプタについては**検査であって証明ではない**。トレースは有限個（48 本、各 24 手、2 つのプロセス）で、モデルのすべての実行を尽くさない。
- SQLite について照合しているのは、1 つのスレッドの中で手を順に実行した結果である。2 つの接続は同じファイルを使うが、同時に書き込む競合は起こしていない（SQLite の直列化に任せている）。
- 参加する集約の feed は道具が演じる。参加する集約のイベントストアの `sagaChangesSince`（メモリ上・SQLite）は段階 3c のシナリオで確かめていて、トレースの対象ではない。`translate` は利用者のコードで、検証しない。
- 期限（下記）は扱わない。

### 期限（タイムアウト）の扱い（案。実装しない）
§1 のとおり、時間はモデルに入れず、期限切れは入力として届ける。いまは利用者が、時刻を見て `recordFact` で期限切れの事実（例の `timedOut`）を記録する。
- **案 A（現状のまま）**: 期限の判定と記録は、生成物の外で利用者が書く。費用はかからないが、期限を「いつ」確かめるかの仕組みが例ごとに手書きになる。
- **案 B（期限をコマンドとして出す）**: Saga が、期限の予約を、タイマーという参加する集約へのコマンドとして出す（例: `schedule (sagaId, at)`）。期限が来たらタイマーが相関つきのイベントを追記し、`deliver` が期限切れの事実として届ける。モデルと定理は変わらない（タイマーは参加する集約の 1 つで、期限切れは事実の入力）。時刻を判定するのはタイマーの実装で、domainc の外に残る。
- **案 C（駆動する層が時刻を受け取る）**: `runOnce(sagaId, now)` に時刻を渡し、Saga の状態にある期限と比べて期限切れの入力を記録する層を生成する。生成器と、Saga の形（期限を返す関数）を変える。時刻の判定が生成物に入るため、モデルにも時刻を入れる必要が出る（§1 の「時間はモデルに入れない」と衝突する）。
- **既定案**: 案 B を書き方として推奨し、例とガイドで示す。生成器とモデルは変えない。案 C は採らない。タイマーの層を生成するかどうかは、利用例が集まってから別に決める。

### 段階 4 でしていないこと
- 期限の実装（上の案）。
- 複数のスレッド・プロセスから同時に SQLite に書き込む競合の検査。
- 参加する集約のイベントストア（`sagaChangesSince`）をトレースに入れること。

## 段階 5 の実装（2026-12-31。2027-01-01 に所有者が追認）: 期限（案 B: タイマーという参加する集約）
段階 4 の既定案のとおり、期限を案 B で実装した。Saga は期限の予約を、タイマーという参加する集約へのコマンドとして出す。期限が来たらタイマーが相関つきのイベント `fired` を追記し、`deliver` が利用者の `translate` を通して期限切れの事実（Checkout の `timedOut`）として届ける。Saga のモデル（`Saga`・`SagaRuntime`）と既存の定理、生成器の公開 API は変えていない。

### 時刻はどこから入るか
- **期限の時刻**は、Saga の入力（Checkout の `placed` の `deadline`）として入り、予約のコマンド `schedule (deadline, due)` の引数としてタイマーに渡る。
- **いまの時刻**は、タイマーへのコマンド `fire (deadline, now)` の引数 `now` として入る。`fire` を出すのは domainc の外のもの（cron、スケジューラ）で、生成の対象にしない。
- `react` は時刻を問い合わせない。§1 の「時間は入力」のまま、時刻は 2 つの経路（Saga の入力とタイマーのコマンドの引数）でしか入らない。

### 加えたもの
| 対象 | 内容 |
|---|---|
| `examples/checkout/Timer.lean` | 参加する集約 Timer。コマンドは `schedule (deadline due)`・`cancel (deadline)`・`fire (deadline now)`、イベントは `scheduled`・`cancelled`・`fired`。`fire` は、予約があり、期限が来ていて（`due ≤ now`）、取り消されておらず、まだ発火していないときだけ受理する。予約の時刻の名前は `due`（`at` は Lean の予約語） |
| `examples/checkout/Checkout.lean` | `placed` で引当・仮押さえと一緒に `timer.schedule` を出す。決着したら（完了でも断念でも、期限切れによる断念でも）`timer.cancel` を出す。タイマーへのコマンドの結果は状態を変えない（取り消しの拒否は、タイマーがすでに発火したことを意味する）。取り消しは補償ではない（`compensation` は `none`） |
| `compiler/DomainC/SagaGen.lean` | トレースに 2 つ目の feed `timer` を加えた（下記） |
| `tests/differential/saga_conformance.mjs` / `.py` | feed ごとに `sagaChangesSince` を演じ、`deliver(feed, …)` をその feed のチェックポイントで実行する。送信の `race` で、もう一方のプロセスにタイマーの feed を配達させる |

### Checkout の形の変化（段階 4 との互換）
- 入力 `placed` に `deadline` が加わり（5 つの引数）、状態に `deadline` が加わり、コマンドの型に `timer` の場合が加わった。段階 4 で生成した Checkout の層・フィクスチャ・Saga のストアの中身とは互換がない（Checkout は段階 4 で加えた例で、利用者はいない）。生成器の公開 API（ポート、`createSagaRunner`、`deliver`、SQLite のスキーマ）は変わっておらず、既存の SQLite ファイルはそのまま開ける。
- Fulfillment とプロジェクト側の Saga の形は変わらない。

### 例で証明したこと
| 定理 | 内容 |
|---|---|
| `Checkout.compensates`・`terminates` | 証明し直した（不変条件を、「各相で何が受理されていないか」と「決着したら取り消しを出した」の形に改めた） |
| `release_accepted`・`cancelHold_accepted` | 変わらない（段階 4 のまま） |
| `timedOut_after_completed` | 完了したあとに届いた `timedOut` は、構成（状態・未着・発行・受理）を変えない（`feed cfg .timedOut = cfg`） |
| `timedOut_gives_up_only_unsettled` | `timedOut` が状態を変えるなら、元の状態は決着しておらず、結果は断念である |
| `timer_cancelled` | 到達できるすべての構成で、決着したら `timer.cancel` を出している |
| `compensation_timer` | タイマーへのコマンドに補償はない |
| `deadline_fires_once` | Checkout が予約した期限は高々 1 回しか発火しない（`fire` が受理されたあと、どのイベントが追記されても、同じ期限の `fire` は拒否される）。Timer の `fire_at_most_once` から |
| `deadline_cancelled_no_fire` | Checkout の出す取り消しが受理されたら、その期限は発火しない（あとに何が追記されても）。Timer の `fire_after_cancel` から |
| `deadline_not_early` | Checkout の出す予約が受理されたら、`now < deadline` の `fire` は拒否される（あとに何が追記されても）。Timer の `fire_not_before` から。予約がなければ `fire` はそもそも拒否される |
Timer の定理は Checkout の定義に触れないので（`E_UNRELATED_STATEMENT`）、Checkout の予約・取り消しについての定理として `safety` に登録した。

### 2 つの feed と、返信と期限切れの競合（トレース）
- **feed**: 参加する集約の feed（`parts`）とタイマーの feed（`timer`）を、別々のチェックポイント `saga-feed:<feed>` で配達する（生成した `deliver` は段階 3c から feed ごとのチェックポイントを使っている）。`emit` と `deliver` の 3 回に 1 回がタイマーの feed。タイマーの追記のイベントは、事実のうちデータを持たないもの（例では `timedOut`。利用者の `translate` が `fired` を写したものにあたる）。事実の ID は段階 4 のまま `<feed>/<集約の ID>/<版>`。
- **手**: タイマーの feed でも、チェックポイントの喪失・クラッシュ・並行の配達が起こる。送信の新しい計画 `race`: 参加する集約がコマンドを記録したあと、駆動する層が結果を記録する前に、もう一方のプロセスがタイマーの feed を配達する。期限切れが先に記録されれば、結果の記録は版の衝突になり、読み直して続ける。どちらが先でも、モデル（段階 2 の `recordFact` と `recordReply`）と一致することを照合する。
- **フィクスチャに現れること**（Checkout）: タイマーの追記と配達、タイマーのチェックポイントの喪失のあとの配達、完了したあとに届いた期限切れ（`timer.after_completed`）、返信と期限切れの競合で期限切れが記録されたもの（`send.race.recorded`）。e2e がこれらの件数が 0 でないことを確かめる。

### 検証
- `domainc check --entry Domain.Checkout`: `saga.*`、`safety`（上の定理を含む）、`runtime.saga.*` がすべて証明済み。
- e2e `TestSagaTwoInFlight`: トレースを、TypeScript の 2 つのバックエンドと Python で、メモリ上と SQLite の両方で再生し、失敗 0。段階 4 の変異に加えて、次を両言語で検出する: **2 つの feed が 1 つのチェックポイントを共有する** `deliver`（TypeScript はメモリ上、Python は SQLite）、**決着したあとに `timer.cancel` を出さない** Saga のコード（生成した `react` から `cancelTimerCmd` の呼び出しを除く。モデル側では `timer_cancelled` が、この性質を証明している）。
- e2e `TestSagaRunner`（Fulfillment）と `TestProjectSaga`: 2 つの feed と `race` を含むトレースで、段階 3d・4 の変異を引き続き検出する。

### 主張の範囲
- 生成した層・アダプタについては、段階 4 と同じく**検査であって証明ではない**。
- **タイマーを動かすもの**（期限の来た予約を見つけて `fire` を出す cron やスケジューラ）は対象外。`fire` が出されなければ期限切れは届かない（`saga.terminates` は「行き詰まらない」ことで、期限切れが届くことは主張しない）。時計の正しさ・遅れも対象外。
- タイマーの feed はトレースでは道具が演じる。タイマーのイベントストア・`translate`（`fired` から `timedOut` への写し）は利用者のコードで、検証しない。
- タイマーを参加する集約として生成するかどうか（タイマーの層の生成）は、段階 4 の既定案のとおり、利用例が集まってから別に決める。

### 段階 5 でしていないこと
- タイマーを動かすもの（cron など）の生成。
- 複数のスレッド・プロセスから同時に SQLite に書き込む競合の検査（段階 4 から残っている）。
- 参加する集約・タイマーのイベントストア（`sagaChangesSince`）をトレースに入れること（段階 4 から残っている）。

## 段階 6 の実装（2027-01-01。同日、所有者が追認）: 参加する集約のイベントストアをトレースに入れる
段階 4・5 のトレースでは、`deliver` が読む feed（`sagaChangesSince` が返す相関つきの追記の列）を道具が演じていた。段階 6 では、参加する集約の**生成したイベントストア**に追記し、その `sagaChangesSince` を `deliver` に読ませて、モデルと照合する。Saga のモデルと既存の定理、生成器（テンプレート）は変えていない。

### 調べたこと: イベントストアはどこにあるか
- 参加する集約のイベントストア（`InMemoryEventStore`・`SqliteEventStore`。相関つきの `append(…, sagaId)`、`sagaChangesSince`、表 `domainc_appends`・`domainc_saga_appends`）は、集約のエントリを `--arch clean` で生成した層にある。Saga の層（`saga := true` のエントリ）には含まれない。
- Checkout の参加する集約のうち、エントリとして登録されているのは Inventory だけで、Payment と Timer はエントリではない。ただし、イベントストアのアダプタはイベントの型について汎用で（SQLite のものは Codec を受け取る）、集約の定義に依存しない。
- そこで道具は、`Domain.Inventory` を生成した層のイベントストアを、**道具自身のイベントの型**で使う。2 つの feed（`parts`・`timer`）のそれぞれに 1 つのイベントストアを置く。これで、トレースの照合の対象は、生成したアダプタの相関つきの追記・`sagaChangesSince`・SQLite のスキーマと問い合わせになる（どの集約のエントリでも、アダプタは同じテンプレートから生成される）。

### 加えたもの
| 対象 | 内容 |
|---|---|
| `compiler/DomainC/SagaGen.lean` | `emit` に、参加する集約が追記するイベント（`stored`）を載せる: 事実を運ぶ参加する集約のイベント `{"fact": 入力}`、タイマーの `{"fired": {"deadline": …}}`、`translate` が何も返さないもの `{"other": null}`。フィクスチャに、`fired` を写す先の入力 `timerInput`（例では `timedOut`）を載せる。タイマーの feed の入力は、この 1 つに絞った |
| `tests/differential/saga_conformance.mjs` / `.py` | 引数に参加する集約の層を加えた。`emit` を、生成したイベントストアへの相関つきの追記として実行する。トレースが飛ばす sequence は、Saga の ID のない追記（別の集約 `filler`）で埋める。追記のあと、`sagaChangesSince(sequence - 1)` がトレースの sequence・集約・Saga の ID・版・イベントのとおりの 1 件を返すこと、`translate` がトレースの入力を返すことを照合する。`deliver` は、各プロセスが自分のイベントストア（SQLite では自分の接続）の `sagaChangesSince` を読む |
| `tests/e2e/saga_test.go` | `participantLayers`: `Domain.Inventory` の層（TypeScript をコンパイルしたものと Python）を生成し、3 つのテスト（`TestSagaRunner`・`TestSagaTwoInFlight`・`TestProjectSaga`）の再生に渡す |

### 決めたこと
- **SQLite のファイル**: イベントストアは feed ごとに別のファイルにし、Saga のストア（とチェックポイント）のファイルとも分けた。参加する集約は別のサービスで、自分のストアを持つ、という配置に合わせた。2 つの feed が 1 つのファイルを共有すると、`domainc_appends` の sequence が 2 つの feed で混ざる（トレースは feed ごとに sequence を数える）。プロセスごとに、各ファイルへ別の接続を開く。
- **メモリ上**: feed ごとに 1 つの `InMemoryEventStore` を、2 つのプロセスで共有する。
- **版と sequence**: 生成したイベントストアの付け方（版は追記の前の集約の版、sequence はストア全体の追記の通し番号）は、段階 4 のモデル側の想定と一致していて、変える必要はなかった。トレースが 1 つ飛ばす sequence は、Saga の ID のない追記にあたる。
- **フィクスチャの互換**: `emit` に `stored` が、フィクスチャに `timerInput` が加わった（追加だけで、既存の項目は変わらない）。道具の引数に参加する集約の層が加わった。

### 検証
- e2e `TestSagaRunner`（Fulfillment）・`TestSagaTwoInFlight`（Checkout）・`TestProjectSaga`（プロジェクト側の Saga）: 生成したイベントストアを通したトレースを、TypeScript の 2 つのバックエンドと Python で、メモリ上と SQLite の両方で再生し（プロジェクト側は Python）、失敗 0。
- `TestSagaTwoInFlight` で、イベントストアの次の変異を両言語で検出する: `sagaChangesSince` がチェックポイントと同じ sequence の追記も返す（`>` を `>=` に。TypeScript はメモリ上、Python は SQLite）、相関つきの追記で別の Saga の ID を記録する（同）、SQLite のイベントストアが sequence の順に返さない（両言語の SQLite）。段階 3d・4・5 の変異も引き続き検出する。

### 主張の範囲
- 生成した層・アダプタについては、これまでと同じく**検査であって証明ではない**。
- `translate` は道具のもの（道具のイベントの型を Saga の入力に写す）で、利用者の `translate` は検証しない。参加する集約のイベントの型（Inventory・Payment・Timer の実際のイベント）での追記と `translate` は、トレースの対象ではない。
- 参加する集約の判定（`decide`）とコマンドの受理は、これまでどおりトレースのオラクルが演じる。イベントストアに追記するのは道具で、Saga が送ったコマンドの結果としての追記ではない。
- 複数のスレッド・プロセスから同時に書き込む競合は対象外（手は 1 つのスレッドで順に実行する）。

### 段階 6 でしていないこと
- 同時書き込みの競合の検査。
- 参加する集約の実際のイベントの型と、利用者の `translate` の検証。

## 段階 7 の実装（2027-01-01。同日、所有者が追認）: SQLite への同時書き込みの競合（ストレステスト）
段階 4〜6 のトレースは、2 つのプロセスの手を 1 つのスレッドで順に実行していた。段階 7 では、複数の OS プロセスが同じ SQLite のファイルに実際に同時に書き込むストレステストを加えた。Saga のモデルと定理、生成器（テンプレート）と公開 API は変えていない。ストレステストで、生成物の不具合（競合で壊れる箇所）は見つからなかった。

### 加えたもの
| 対象 | 内容 |
|---|---|
| `tests/differential/saga_stress.mjs` / `.py` | ストレステストの道具（TypeScript と Python で同じ操作・同じ検査）。N 個（既定 4）のプロセスを同時に起動する |
| `tests/e2e/saga_test.go` | `TestSagaConcurrentSqlite`: Checkout と Fulfillment を、TypeScript（default）と Python で、決まった seed（1〜3）で実行し、すべての検査が通ること。変異を検出すること |

### ストレステストの形
- **ファイル**（段階 6 と同じ配置）: `saga.db`（Saga のストアとチェックポイント）、`parts.db`・`timer.db`（feed。`Domain.Inventory` の層の生成したイベントストアを、道具のイベントの型で使う）、`participant.db`（コマンドを受ける参加する集約。生成したイベントストアに、コマンド ID つきの append で高々 1 回適用し、拒否は `refuse` で記録する。受理か拒否かはコマンド ID のハッシュで決める）。
- **操作**（各プロセスが自分の接続で、乱数で選んで一定回数くり返す。4 つの Saga のインスタンスに対して）: `recordFact`（新しい ID と、ほかのプロセスも使う ID）、`runOnce`、`deliver`（parts と timer）、feed への相関つきの追記、チェックポイントの喪失。参加する集約は 1 割弱の送信に `retry` を返す。
- **強制終了**: 参加する集約がコマンドを記録した直後と、配達の途中で、プロセスが自分を SIGKILL で止めることがある。止まったプロセスの代わりに、新しい接続を開いた別のプロセスを起動する（1 つの枠につき 2 回まで）。
- **一時的な失敗**: SQLITE_BUSY は再試行として数える（接続の busy timeout は 10 秒で、実行では 0 回だった）。それ以外の例外は、どれも失敗とする（正しい実装は、競合を例外ではなく結果で返す）。

### 終わったあとの検査
すべてのプロセスが止まったあと、1 つのプロセスが `deliver` と `runOnce` を、何も起きなくなるまで回して落ち着かせ、各インスタンスについて次を確かめる。
- Saga のストアに、同じ入力の ID が 2 回記録されていない。
- 参加する集約は、各コマンド ID を高々 1 回だけ適用または拒否していて、両方はしていない。Saga のストアに記録された結果は、参加する集約の記録と一致する。
- 保存されたログは、モデルの到達可能な構成である（`saga_log_reachable` の検査版）: 各結果は、それより前の入力が出し、まだ結果のないコマンドについてのもので、そのコマンドの結果である（生成した `view` と `replyTo` で判定する）。生成した `view` の状態は `react` の畳み込みと一致する。
- 落ち着いたあと、未着のコマンドがない。
- feed の相関つきのイベントのうち、インスタンス宛てで入力に写るものは、ちょうど 1 回ずつ記録されている。feed にないイベントの ID は記録されていない。
- 断念したインスタンスは、受理されたコマンドのうち補償を持つものの補償を出している（`saga.compensates` の検査版）。タイマーを使うインスタンス（Checkout）は、決着したら `timer.cancel` を出している。

### 検証
- e2e `TestSagaConcurrentSqlite`: Checkout と Fulfillment、TypeScript と Python、seed 1〜3 のすべてで検査が通る。いずれかの実行で、プロセスの強制終了が起きていること。変異のない実装を、別の seed で 40 回（各言語 20 回）実行し、誤った失敗は 0 回だった。
- 変異（Checkout で、6 つの seed のうち 1 つでも失敗すれば検出とする）を、両言語で検出する: **版を確かめずに記録する SQLite の Saga のストア**（版の比較を外し、呼び出し側の版の次の位置に挿入する）、**コマンド ID の重複を確かめない参加する集約のイベントストア**。どちらも、スキーマの一意制約の違反（例外）として現れ、検査で失敗になる。

### 主張の範囲
- **乱数による検査であって、証明でも網羅でもない**。決まった seed の数回の実行で、プロセスの交互の順序は OS のスケジューラが決める（再現は保証しない）。検査が通ることは、競合の不具合がないことを意味しない。
- 対象は SQLite のアダプタと、1 つのマシンの上のプロセスである。ほかのデータベース、ネットワーク越しのファイルシステム、電源断（`fsync` の保証）は対象外。
- Saga のストアの版の比較を外した変異は、スキーマの一意制約（`(saga_id, position)`）が例外として捕らえる。スキーマを変えた場合、この検査で同じ変異が捕まるとは限らない。
- 参加する集約の判定と、feed のイベントの型・`translate` は道具のもの（段階 6 と同じ）。

## 主張の範囲（重要）
段階 1〜7 を終えた時点の、この ADR の主張をまとめる。
### 証明したこと（Lean のカーネル。使う公理は propext・Quot.sound・Classical.choice だけ）
- **Saga ごとの義務**（例ごと、利用者の Saga ごと）: `saga.terminates`（行き止まりがない）、`saga.compensates`（断念したら、受理された補償可能なコマンドの補償を出している。断念のあとに届いた結果も）、`saga.compensation_accepted`（参加する集約の `decide` から、補償が受理されること。干渉の仮定 `Allowed` つき）。例では、期限についての安全性（Checkout の `timedOut_after_completed`・`timedOut_gives_up_only_unsettled`・`timer_cancelled`、タイマーの発火が高々 1 回・取り消しのあと・期限の前に起きないこと）。
- **駆動のモデル**（段階 2。すべての Saga とすべての参加する集約について）: `runtime.saga.*`。コマンドは高々 1 回適用される、入力は高々 1 回記録される、保存された状態は入力の畳み込み、保存されたログは到達可能、保存された Saga に `saga.compensates` が成り立つ、結果は参加する集約の記録どおり、邪魔されなければ追いつく、など。`sexec` がモデルの 1 手か何もしないこと（`sexec_sound`）。

### トレースで照合したこと（検査。段階 3d〜6）
- 生成した層（TypeScript の 2 つのバックエンドと Python）が、駆動のモデルを実行したトレースの各手のあとに、モデルと同じ Saga のストアを持つこと。メモリ上と SQLite の両方で。
- トレースは、送信の `retry`・クラッシュ・割り込み、事実の重複、2 つの feed の配達（チェックポイントの喪失、配達中のクラッシュ、並行の配達）、返信と期限切れの競合を含む。feed は、参加する集約の生成したイベントストアの `sagaChangesSince` を通る（段階 6）。
- 駆動・アダプタ・Saga のコードを書き換える変異（段階 3d で 3 種、段階 4 で 3 種、段階 5 で 2 種、段階 6 で 3 種）を、両言語で検出する。

### ストレスで検査したこと（乱数による検査。段階 7）
- 複数のプロセスが同じ SQLite のファイルに同時に書き込み、途中で強制終了しても、入力の二重記録・コマンドの二重適用・結果の食い違い・到達できないログ・feed のイベントの取りこぼしや二重記録が起きないこと。

### 対象外のこと
- **分離性（Isolation）はない**。Saga の途中の状態は、ほかの処理とクエリから見える。集約をまたぐ不変条件は途中では成り立たない。成り立たせたい場合は、利用者が「確定前」を表す状態（セマンティックロック）を集約の仕様に書く。
- 集約をまたぐ規則について保証するのは、§3 で利用者が仕様に書いて証明した性質だけである。ADR-0064 の「仕様の外に書いた規則は何も保証しない」は変わらない。
- **活性**: 「いつか必ず終わる」は証明しない。`saga.terminates` は「終われない状態がない」こと、`saga_catch_up` は「邪魔されなければ追いつく」ことである。期限切れが実際に届くことも主張しない。
- **生成した層とアダプタの正しさの証明**: 検査だけである（ADR-0049、ADR-0050）。モデルの前提（入力の記録と追記が不可分、`changesSince` の順序の要求）をアダプタが満たす必要がある。
- **タイマーを動かすもの**（期限の来た予約に `fire` を出す cron やスケジューラ）と、時計の正しさ。
- **利用者の `translate`** と、**参加する集約の実際のイベントの型**での追記と配達（トレースとストレステストは、生成したイベントストアを道具のイベントの型で使う）。
- domainc の外のシステム（決済代行など）への手は、利用者がポートとして書く。その手が冪等であること、取り消せることは保証しない。取り消せない手（ピボット）のあとに補償を置かない設計は、利用者が仕様で表す。
- SQLite 以外のデータベース、ネットワーク越しのファイルシステム、電源断。

### 残る課題（利用例が集まってから決める）
- タイマーの層（と、`fire` を出すもの）を生成するか（段階 4 の既定案のまま、いまは書き方を示すだけ）。
- 利用者の `translate` を支える仕組み（型つきの雛形の生成、参加する集約のイベントから Saga の入力への写しを仕様に書くこと）。
- Go と Rust の駆動する層（いまは TypeScript と Python だけ）。
- SQLite 以外のアダプタ（PostgreSQL など）と、その同時書き込みの検査。
- 複数の Saga のインスタンスをまたぐ性質（例: 在庫の合計）を仕様に書く方法。

## 選ばなかった案
- **対象外のまま（ADR-0064 の既定案）**: 実装の費用はかからないが、補償の出し忘れと二重適用の誤りが利用者の手書きに残る。ADR-0052・0055 で、決定的な ID と巡回の部品がすでにあり、Saga はその組み合わせで駆動できる。
- **コレオグラフィ**: §1 のとおり。規則が散らばり、`saga.compensates` を 1 つの仕様で述べられない。
- **分散トランザクション（2 フェーズコミット）、複数の集約をまたぐ版の条件**: 外部ランタイム依存を持たないという約束（README）と、アダプタへの要求（ADR-0054）を大きく増やす。純粋性も得られない。
- **Saga の状態を、イベント列ではなく現在の状態として保存する**: 入力を高々 1 回だけ適用する仕組み（ADR-0052）を流用できず、`saga_state_is_fold` も述べられない。
- **`react` が外部に問い合わせられるようにする**: ADR-0064 §1 の案 B と同じ理由で採らない。

## ADR-0066 との関係（2026-12-31 所有者の判断: 両方残す）
ADR-0066 は、ADR-0064 の決定のまま、Saga の進行役を 1 つの集約の Decider として書く形を示した（`examples/order-saga`）。この ADR はそれを置き換えず、Saga の書き方を 2 つ並べる。

| | ADR-0066（進行役を集約にする） | この ADR（プロセスマネージャ） |
|---|---|---|
| 仕様 | `DataDecider` 1 つ。返事がコマンド、依頼がイベント | `Saga`（`react : S → In → S × List Cmd`）と、参加する集約の Decider |
| コンパイラ | 変えない。どの言語にも生成できる | `[[saga]]`、駆動する層（TypeScript・Python） |
| 証明 | 進行役の判断（計画どおりに送る、補償の数量など） | Saga の義務（`saga.*`）と、複数の集約を駆動する規則のモデル（`runtime.saga.*`） |
| 配信・中継 | 利用者が書く（`Relay` を手本にする） | コマンドの ID・結果の記録・相関を生成する。モデルとの対応はトレースで検査する |

参加するサービスが domainc の外にある場合や、Go・Rust で動かす場合は ADR-0066 の形を使う。参加する集約も domainc で書き、補償の出し忘れと二重適用を生成した層に任せたい場合は、この ADR の形を使う。

## 所有者が追認した既定案
- この ADR を採り、ADR-0064 の既定案（Saga はモデル化・生成の対象外）を改めて、「対象にする」と決めた。段階 1 から始める。
- 相関の方法は案 A: イベントストアのポートに、追記と一緒に Saga の ID を記録する省略可能な引数を加える。案 B（利用者が `In` から Saga の ID を引く関数を書く。ドメインの値に `Nat` の ID が要る）は採らない。
- 参加する集約は、別のエントリ（別の `[[domain]]`）にまたがってよい。Saga のモジュールが参加するドメインのモジュールを import し、`[[saga]]` として登録する（ADR-0033 と同じ許可を要する）。
- `saga.compensation_accepted` は、補償のコマンドを持つ Saga では必須の義務とする。
- 駆動する層は、`--arch clean` と同じく TypeScript と Python だけで生成する。Go と Rust は対象外。
- 期限は、段階 4 の既定案のとおり案 B（タイマーという参加する集約へのコマンドとして出し、期限切れを `deliver` で事実として届ける）を推奨の書き方とする。案 C は採らない（2026-12-31 追認）。

## 影響
- ADR-0064 の「所有者が追認した既定案」の Saga の項に、この ADR で改めたことを書き添えた。段階 1 の完了時に、`docs/guide.md` の「集約をまたぐ規則」の表（2 つ目の形の「自分で守る前提」）を更新する。
- この ADR の時点では、生成物・manifest・プロトコルは変えない。各段階の実装で変える。
