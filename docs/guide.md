# 実ドメインを書く手順

業務ドメインを domainc で仕様にし、証明し、コードを生成してアプリから使うまでの手順です。動く例は `examples/subscription/`（サブスクリプション課金）にあります。この文書の手順はすべて、そこで実際に使ったものです。

## 0. 全体の流れ

1. Lean でドメインを書く: 状態・コマンド・イベント・エラー、`decide` / `evolve`
2. 不変条件を証明する（正当なすべての履歴で成り立つことを示す）
3. 登録する（プロジェクトの `domainc.toml` の `[[domain]]`。または `compiler/Registry.lean`）
4. `verify` / `generate` / `testgen` / `graph --abstract` を実行する
5. 生成された TypeScript をアプリのドメイン層として呼ぶ

## 1. ドメインを書く（データ付き Decider）

```lean
import DomainC.Model.DataDecider
namespace Domain.Subscription
open DomainC

inductive Status where | none | trial | active | pastDue | cancelled
  deriving DecidableEq, Repr

structure Command where
  kind : CommandKind
  plan : Plan
  day : Nat          -- 時刻はコマンドで明示的に渡す（生成コードは純粋関数）
  deriving DecidableEq, Repr

def decide (s : Sub) (c : Command) : Except Error (List Event) := ...
def evolve (s : Sub) (e : Event) : Sub := ...
def replay (h : List Event) : Sub := h.foldl (fun s e => evolve s e) initial
def decider : DataDecider Sub Command Error Event := ⟨initial, decide, evolve⟩
```

### 書けるもの（lowering の許可リスト）
- 型: `Bool`、`Nat`、`Int`、`Unit`、`Prod`、`Sum`、`Option`、`Except`、`List`、ユーザーの enum と structure、**データを持つコンストラクタの帰納型（variant）**（ADR-0034）
- 式: `if`/`then`/`else`、`let`、比較、`+`、`-`（Nat は 0 で止まる）、`*`、Nat の `/` と `%`（`x / 0 = 0`、`x % 0 = x`。ADR-0031）、`&&`、`||`、`!`、`List.foldl`、`List.length`、`List.map`、`List.filter`、`List.any`、`List.all`、`List.find?`、`++`（#111、ADR-0035。内部では `foldl` に展開され、翻訳検証で元の関数と一致することを確かめる）、リストのリテラル、他のユーザー定義の呼び出し
- パターンマッチ: enum、structure、variant、`Option` への `match`（ワイルドカードやネストしたパターンも可。`Option` は #110）

### 書けないもの（拒否され、理由が表示されます）
- 再帰、`Nat` や `List` へのパターンマッチ、`String`、高階関数を引数に取る関数、型クラスの多相性、Int の除算

イベントは variant で書くと、不正な組み合わせを型で防げます。

```lean
inductive Event where
  | charged (amount : Nat)
  | refunded (amount : Nat)
  | cancelled
```

### 集約の境界と、集約をまたぐ規則（ADR-0064）
domainc が証明し生成するのは、1 つの集約の純粋関数（`decide` / `evolve` / `replay`）だけです。どこまでが証明の範囲かは、規則が集約の中で閉じているかで決まります。

- **集約の中の規則は、すべて仕様に書けます。** 判断に要るのはその集約のイベント列だけで、生成する層が「履歴を読む → `replay` → `decide` → 追記」を行います。仕様に書いて `safety` に登録した規則は、証明の範囲に入ります。
- **`decide` は外部に問い合わせられません。** リポジトリやポートを渡す引数はありません。時刻・外部の事実など、判断に要るが外部にあるものは、コマンドのフィールドとして渡します（上の `day : Nat`）。
- **集約をまたぐ規則は、証明の範囲の外です。** 例: メールアドレスの一意性、複数の集約で分け合う上限。生成する層はこの判断を行わないので、自分で生成物の外に書きます。manifest の `verified` は、仕様に書いた規則についての主張です。仕様の外に書いた規則については何も保証しません。
- **「確かめてから追記する」は不可分ではありません。** 他の集約を読んで確かめてから追記するまでの間に、並行した処理がその事実を変えることがあります。版を条件とする追記（ADR-0049）が守るのは、1 つの集約だけです。

集約をまたぐ規則は、次の形で書きます（組み合わせてかまいません）。

| 形 | やり方 | 証明の範囲に入るもの | 自分で守る前提 |
|---|---|---|---|
| 判断は `decide`、事実は入力 | 外部の事実をコマンドのフィールドにし、拒否するかどうかを `decide` で決める | 「事実がこうなら、こう判断する」という規則 | 事実が正しいこと。読んでから追記するまでに変わらないこと |
| 制約そのものを集約にする | 一意であるべき値ごとにストリームを持ち（例: メールアドレスごとの予約）、受理・拒否をその集約の `decide` で行う | 予約の集約の中の一意性（並行しても守られる） | 元の集約と予約の集約の連携（片方だけ成功したときの補償など）。補償は、下の Saga として仕様に書いて証明できる |
| ストアの一意制約 | アダプタが、イベントの追記と同じトランザクションで、一意制約のある行を書く（コマンド ID と同じやり方。ADR-0052） | なし | アダプタが追記と同じ不可分な書き込みで行うこと |

判断（「使われていれば拒否する」）はできるだけ仕様に残し、外に出すのは事実の取得だけにしてください。並行して破れては困る制約は、1 つ目の形だけでは守れないので、2 つ目か 3 つ目と組み合わせます。

例えば、メールアドレスの変更で「他のユーザーが使っていないこと」を確かめる場合は、次のような骨組みになります（`String` は書けないので、メールアドレスはアプリ側で ID にして渡します）。

```lean
structure Command where
  kind : CommandKind     -- changeEmail など
  email : Nat            -- メールアドレスの ID
  emailTaken : Bool      -- 仕様の外から来る事実。アプリが読んで渡す
  deriving DecidableEq, Repr

def decide (s : User) (c : Command) : Except Error (List Event) :=
  match c.kind with
  | .changeEmail => if c.emailTaken then .error .emailTaken else .ok [.emailChanged c.email]
  ...
```

アプリは、コマンドを送る前に `emailTaken` を読んで入れます。読んでから追記するまでの競合も防ぎたい場合は、メールアドレスごとの予約の集約か、ストアの一意制約を併用します。

#### 複数のサービスにまたがる手順（Saga。ADR-0066）
注文 → 在庫の確保 → 決済 → 出荷のように、データベースの違う複数のサービスにまたがる手順で、途中の失敗をそれまでの手順の取り消し（補償）で戻す場合は、**Saga の進行役そのものを 1 つの集約にします**。動く例は `examples/order-saga/` にあります。

- 1 つの Saga につき 1 本のストリームを持ちます。コマンドは参加サービスからの返事（`stockReserved`、`paymentFailed` など）、イベントは進行役が知った事実と、参加サービスへの依頼（`releaseRequested qty` など）です。
- 依頼をイベントとしてイベントストアに書き、中継がそれを読んで送ります（イベントストアが Outbox を兼ねます）。イベントから送るコマンドへの対応は純粋関数（例の `outgoing`）にして、`ir_decls` に入れて生成します。
- 「出荷は決済の成功のあとだけ」「補償で戻す数量は確保した数量に等しい」「終わった Saga に中途半端な手順が残らない」「同じ返事がもう一度届いても何も送らない」は、進行役の判断なので証明できます（例の `sent_is_plan`、`release_matches_reservation`、`finished_settled`、`redelivery_emits_nothing`）。
- 証明の範囲外: 依頼と返事が届くこと、参加サービスが依頼どおりに動くこと、時間切れ。中継は少なくとも 1 回送るので、参加サービスは同じ依頼の重複に耐えるように作ってください（依頼のイベントの位置を ID にして、同じ ID には同じ返事を返す、など）。
- 参加する側も domainc の集約として書く場合は、次の節の Saga（ADR-0067）も使えます。結果の記録・コマンドの ID・補償の出し忘れの検査を、生成した層と証明が受け持ちます。

### 複数の集約の連携（Saga。ADR-0067）
複数の集約を順に動かし、途中で失敗したら前の手を取り消す処理は、Saga として仕様に書けます（`import DomainC.Model.Saga`）。Saga も純粋関数で、外部には問い合わせません。動く例は `examples/fulfillment/Fulfillment.lean` です（注文が提出されたら在庫を引き当て、注文を承認する。失敗したら注文を取り消すか、引当を戻す）。

Saga のエントリ（`compiler/Registry.lean` で `saga := true` を付けたもの、例: `Domain.Fulfillment`、またはプロジェクト側の `[[saga]]`）は、`domainc generate --arch clean` で、Saga を駆動する層を生成できます（ADR-0067 の段階 3b〜3d。TypeScript と Python）。

プロジェクト側では、`domainc.toml` に `[[saga]]` を書きます（段階 3d）。Saga のモジュールは参加する集約のモジュールを import するので、それらの `[[domain]]` を先に書きます。義務は名前つきで指定し、`terminates`・`compensates`・`compensation_accepted` のどれかが欠けると、Lean のコードを動かす前に設定のエラーになります。

```toml
[[saga]]
name = "Shop"
module = "ShopSaga"
source = "spec/ShopSaga.lean"
safety = []
ir_decls = ["Shop.initial", "Shop.react", "Shop.terminal", "Shop.completed", "Shop.replyTo", "Shop.reply"]
terminates = "Shop.terminates"
compensates = "Shop.compensates"
compensation_accepted = ["release", "Shop.release_accepted"]   # 名前と定理の組（参加する集約と補償のコマンドごと）
net_effect = ["stock", "Shop.stock_kept"]                      # 任意
```

```ts
import { createSagaRunner } from "./gen/main.js";
import { fromPlain } from "./gen/adapters/plain_json.js";
import * as schema from "./gen/adapters/schema.js";
import type { Input } from "./gen/application/saga_runner.js";

const runner = createSagaRunner({
  // 参加する集約へコマンドを届ける。--arch clean の参加する集約なら、
  // commandId と "recordRefusal": true を付けてコントローラを呼び、
  // accepted / duplicate なら "accepted"、rejected（recorded）/ duplicateRejected なら "refused"、
  // それ以外は "retry" を返す
  async send(sagaId, command, commandId) { /* ... */ return "retry"; },
});
// 事実は、プレーンな JSON から作れる（Nat は 10 進の文字列）
const submitted = fromPlain(schema.input, { kind: "submitted", order: "1", sku: "10", qty: "2" });
if (submitted.ok) await runner.recordFact("saga-1", "order-1", submitted.value as Input);
const round = await runner.runOnce("saga-1"); // 結果の未着のコマンドを送り、記録された結果を Saga に戻す
```

- 事実（注文の提出、期限切れなど）は、出どころで決まる ID を付けて `recordFact` で記録します。同じ ID は二度記録されません。
- `runOnce` は、何度呼んでも、どのプロセスから呼んでもかまいません。コマンドは決定的な ID で送られ、参加する集約が記録した結果だけが Saga に戻ります。`retry` の答えがあれば、そこで止まります。呼び続ける仕組み（定期実行など）は自分で用意します。
- Saga の入力のストアと、`deliver` のチェックポイントは、メモリ上のものと SQLite のもの（`sqliteSagaStores(db)` / `sqlite_saga_stores(connection)`。ADR-0067 の段階 3c）を生成します。`createSagaRunner(gateway, stores.store, stores.checkpoints)` のように渡します。参加する集約と同じファイルに置けます。ほかのデータベースのアダプタは、`application/ports/saga_store` のポートを実装して渡します（版と入力の ID の確認と記録を、同じ不可分な書き込みで行うこと）。
- 参加する集約のイベントを Saga に届けるには（段階 3c）、`--arch clean` で生成した参加する集約のリクエストに `"sagaId": "<Saga の ID>"` を付けます。イベントストアは、追記と一緒にその ID を記録します（`sagaChangesSince`）。Saga の側では、`runner.deliver("orders", ordersEventStore, (event, change) => /* 入力、または undefined */)` を呼びます。イベントは、事実 `orders/<集約の ID>/<イベントの版>` として、記録された ID の Saga に入ります。同じイベントを何度読んでも、記録されるのは 1 回です。結果（`replyTo` が None でない入力）には変換できません。戻り値の `sagas` に入った Saga について、`runOnce` を呼びます。
  ```ts
  const delivered = await runner.deliver("orders", orderStores.events, (event, change) =>
    event.kind === "submitted" ? submittedInput(change.aggregateId) : undefined);
  for (const sagaId of delivered.sagas) await runner.runOnce(sagaId);
  ```
  `translate` は利用者のコードで、検証しません。どの値の事実がいつ届いても、駆動のモデルの定理は成り立ちます（届くことは保証しません）。イベントストアのアダプタを自分で書く場合は、`append` の `sagaId` と `sagaChangesSince` を実装します（検査の道具の `eventStore.sagaIds`）。

```lean
def saga : Saga State In Cmd where
  initial := ...
  react := react            -- State → In → State × List Cmd
  terminal := ...           -- 結論が出た（完了、または断念）
  completed := ...          -- 断念せずに完了した
  replyTo := ...            -- 入力が、送ったどのコマンドの結果か（受理なら true）
  compensation := ...       -- コマンドを取り消すコマンド
```

- `In` には、参加する集約のイベント、送ったコマンドの結果、外から来る事実（期限切れなど。時刻は入力として渡す）を入れます。`Cmd` は、宛先の集約とそのコマンドの組です。
- 次の 3 つを証明し、`safety` に登録します。
  | 義務 | 命題 | 内容 |
  |---|---|---|
  | `saga.terminates` | `saga.Terminates` | どの到達可能な状態からも、結論に達する入力がある（行き止まりがない） |
  | `saga.compensates` | `saga.Compensates` | 断念したとき、受理されたコマンドのうち取り消せるものには、すべて取り消しのコマンドを送っている。**断念したあとに届いた受理も含む** |
  | `saga.compensation_accepted` | `D.CompensationAccepted fwd comp Allowed` | `fwd` が受理されたあと、ほかの処理が `Allowed` を満たすコマンドだけを追記していれば、取り消しの `comp` は必ず受理される。参加する集約の `decide` を使って証明する |
- 「到達可能」は、入力がどんな順に届いてもよい、という意味です。結果は、送ったコマンドについて 1 回だけ届きますが、期限切れのあとに届くこともあります。例の `naive_misses_late_reservation` は、期限切れのあとに届いた引当を無視する Saga が `saga.compensates` を満たさないことを示しています。
- `Allowed` は干渉についての前提で、主張の一部です（例: ほかの処理はこの注文の引当を戻さず、出荷しない）。Saga の途中の状態はほかの処理からも見えるので（分離性はない）、この前提が成り立つように、集約の仕様に「確定前」の状態を設けるなどして守ります。
- 状態についての性質から `CompensationAccepted` を示す補題 `compensationAccepted_of` と、到達可能な構成についての帰納法 `Saga.Reachable.induct` があります。
- 証明は Saga の仕様と駆動のモデルについてのものです。生成した層はこのモデルに沿って書かれていますが、検証はしていません（not_verified）。駆動のコードを自分で書く場合は、次の規則を守れば、駆動のモデル（ADR-0067 の段階 2）の定理が当てはまります。
  - Saga の入力を、自分のストリームに ID つきで、版を条件に追記する。結果の ID はコマンドの ID、それ以外は出どころ（集約と版など）。記録済みの ID は拒否する。
  - コマンドの ID を決定的に作る（Saga の ID、入力の位置、出力の位置）。送り直しても同じ ID にする。
  - 参加する集約は、Saga のコマンドの ID を、受理ならイベントと、**拒否でも**、同じ不可分な書き込みで記録する。記録済みの ID は判定しない（拒否を記録しないと、あとで受理されうる。`refusal_not_stable`）。`--arch clean` で生成した参加する集約なら、リクエストに `commandId` と `"recordRefusal": true` を付けて送ると、この記録を行います（ADR-0067 の段階 3a）。結果は、受理なら `accepted`、拒否なら `rejected`（`recorded: true`）、送り直しなら `duplicate` か `duplicateRejected` です。イベントストアのアダプタを自分で書く場合は、`refuse` と `isRefused` を実装します（検査の道具の `eventStore.refusals`）。
  - 結果は、参加する集約が ID を記録したあとで、その記録のとおりに Saga に戻す。
- Saga のエントリでは、`domainc check` が義務（`saga.terminates`、`saga.compensates`、`saga.compensation_accepted.<名前>`。どれかが欠けると検証に失敗）と、駆動のモデルの定理（`runtime.saga.*`）を監査して表示します。これはモデルについての定理で、自分のコードについての主張ではありません。プロジェクト側では `[[saga]]` で指定します（上記）。
- `domainc testgen --runtime --entry <Saga>` は、駆動のモデルを実行したトレース（`<stem>.saga.fixtures.json`）を出力します（段階 3d）。2 つの駆動するプロセス、事実の記録と重複、送ったコマンドの受理・拒否・`retry`・送ったあとのクラッシュ、結果を記録する前にほかのプロセスが割り込む場合を含みます。各手のあとに Saga のストアが持つべき中身が書かれています。リポジトリの `tests/differential/saga_conformance.mjs` / `.py` は、これを生成した層で再生して照合します。証明ではなく検査です。
  - 段階 4 から、トレースには参加する集約の相関つきの追記（`emit`）と `deliver` も入ります。チェックポイントを失ったあと、追記の途中でクラッシュしたあと、もう一方のプロセスが同時に配達したあとでも、同じイベントが 2 回記録されないことを照合します。道具に `sqlite` を渡すと、SQLite の Saga のストアとチェックポイントの上で再生します（プロセスごとに別の接続で、同じファイル）。
  - 段階 6 から、トレースの追記は、参加する集約の生成したイベントストア（メモリ上・SQLite。feed ごとに別のファイル）に実際に行い、`deliver` はその `sagaChangesSince` を読みます。sequence・版・Saga の ID の記録が、トレースのとおりであることを照合します。
  - 段階 7 では、複数のプロセスが同じ SQLite のファイルに同時に書き込み、途中で強制終了するストレステスト（`tests/differential/saga_stress.mjs`・`.py`）で、入力の二重記録・コマンドの二重適用・結果の食い違い・feed のイベントの取りこぼしがないことを確かめています。乱数による検査で、証明ではありません。自分の基盤で SQLite 以外のデータベースを使う場合は、同じ性質（入力の ID の一意性、版の比較と挿入が 1 つのトランザクション、コマンド ID の一意性）をアダプタが満たすことを確かめてください。
  - 結果を待つコマンドが同時に 2 つ以上ある Saga では、駆動する層が送る順序もトレースで照合されます。例は `examples/checkout/Checkout.lean`（在庫の引当と決済の仮押さえを同時に出し、片方が拒否されたら、受理された方を取り消す）です。
- **期限（タイムアウト）**: 時間はモデルに入れません。期限切れは入力（例の `timedOut`）として届けます。書き方は、期限の予約を、タイマーという参加する集約へのコマンドとして Saga から出す形です（ADR-0067 段階 5。段階 4 の案 B）。例は `examples/checkout/Timer.lean` と `Checkout.lean` です。
  - Saga は、期限の時刻を入力（Checkout では `placed` の `deadline`）で受け取り、`timer.schedule (deadline, due)` を出します。決着したら（完了でも断念でも）`timer.cancel` を出します。取り消しは補償ではありません（タイマーが発火したあとは拒否されますが、それで構いません）。
  - いまの時刻は、タイマーへのコマンド `fire (deadline, now)` の引数として入ります。期限が来ていて、取り消されておらず、まだ発火していないときだけ受理され、相関つきのイベント `fired` が追記されます。`fire` を出すもの（cron やスケジューラ）は自分で書きます。domainc は生成しません。
  - `fired` は、タイマーの feed を `deliver("timer", …)` で配達し、`translate` で期限切れの入力に写して届けます。参加する集約の feed とは別のチェックポイント（`saga-feed:<feed>`）を使うので、feed の名前は feed ごとに変えます。
  - 完了したあとに期限切れが届いても何も変わらないこと、期限切れが断念させるのは決着していない状態だけであること、決着したら取り消しを出していることを、Saga の定理として証明しておくと安心です（例の `timedOut_after_completed`、`timedOut_gives_up_only_unsettled`、`timer_cancelled`）。トレースには、2 つの feed と、返信と期限切れの競合（結果を記録する前に、もう一方のプロセスがタイマーの feed を配達する）が入ります。

## 2. 不変条件を証明する

`docs/proof-recipe.md` の定型に従います。条件の多い decide（リストやレコードの状態）は、`decide_ok` で失敗の分岐を閉じ、通った条件に名前を付けてから証明します（`import DomainC.Model.DecideOk`。proof-recipe の 2b）。

```lean
def Inv (s : Sub) : Prop := s.refunded + s.lastCharge ≤ s.charged

theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  decider.step_preserves_of Inv fun ⟨st, pl, gu, ps, lc, ch, rf⟩ c evs hs hd => by
    ...  -- cases（kind、enum フィールド）→ by_cases（残りの条件）→ simp → omega

theorem replay_safe {h : List Event} (hv : decider.Valid h) : Inv (replay h) := by
  rw [replay_eq]
  exact decider.replay_safe Inv (by simp [Inv, decider, initial]) step_preserves hv
```

- `replay_eq` は自分で定義します。`replay` と `decider.replay` が定義上等しいことを示す 1 行です。

  ```lean
  theorem replay_eq (h : List Event) : replay h = decider.replay h := rfl
  ```
- 乗算や除算を含む不等式は、先に補題にします（例: `prorate_le`）。
- 証明で使えるのは、Lean の標準ライブラリ（`List.Nodup`、`List.Pairwise`、`List.mem_map` など）と domainc の補題だけです。Mathlib はありません。
- レコードのリストを一意なキー（ID・SKU など）で検索・更新する集約には、`DomainC.KeyedList` の汎用補題を使います（`import DomainC.Model.DataDecider` で読み込まれます。#192）。キーの関数は `(fun r : Request => r.id)` のように型を明示して渡します。
  - `eq_of_key`: キーが一意なら、キーが等しい要素は同じ要素
  - `find?_key`: `find?` で見つけた要素はリストの要素で、そのキーを持つ
  - `keys_update` / `forall_update`: キーで更新してもキーは変わらず、更新後の要素が条件を満たせば全要素が満たす
  - `update_split`: キーが一意なら、キーで 1 つの要素を更新すると、リストは `l₁ ++ a :: l₂` から `l₁ ++ g a :: l₂` に変わる（合計や Pairwise の証明に使う）
  - `nodup_snoc`: 新しいキーの要素を末尾に追加してもキーは一意
  - 使用例: `examples/approval` の `inv_upd` / `eq_found`、`examples/reservation` の `setStatus_split` / `QtyInv`
- `sorry`、`admit`、`native_decide`、独自の `axiom` は、公理監査で拒否されます。

## 3. 登録する

### プロジェクト側で登録する（推奨。#83、ADR-0033）
自分のリポジトリの `domainc.toml` に書きます。コンパイラ側のファイルは編集しません。コンパイラの場所は書く必要がありません。CLI は、`$DOMAINC_COMPILER_DIR`、`./compiler`、実行ファイルの隣の `compiler/` の順に探します（ADR-0039）。動く例は `examples/booking/`（会議室予約。利用者のリポジトリを想定）です。

```toml
schema_version = 1

[trust]
run_project_lean = true             # このリポジトリの Lean コードの実行を許可する

[[domain]]
name = "Booking"
module = "Booking"
source = "spec/Booking.lean"
data_decider = true
safety = ["Booking.no_overlap", "Booking.replay_safe"]
ir_decls = ["Booking.initial", "Booking.decide", "Booking.evolve", "Booking.replay"]
abstraction = ["Booking.absState", "Booking.decide", "Booking.evolve"]   # graph --abstract 用（任意）
abstract_domain = "Booking.isValid"
event_schemas = ["Booking.Event"]
```

- `[trust] run_project_lean = true` がないと、`E_PROJECT_LEAN_NOT_TRUSTED` で拒否されます。Lean のマクロや `#eval` はコンパイル時に任意のコードを実行できるので、信頼できるリポジトリでだけ許可してください。
- domainc は、実行のたびに `.domainc/build` を作り直し、ソースをコンパイルします（`.gitignore` に `.domainc/` を加えてください）。
- 項目の意味は、下の Registry のエントリと同じです。検証ゲートも同じものが適用されます。
- `abstraction = [抽象化, decide, evolve]`: 具体的な状態を、有限の抽象状態に写す関数です（`graph --abstract` 用。任意）。
- `abstract_domain`: 標本の状態を絞る `State → Bool` の関数です（任意）。不変条件を満たさない標本の状態から出る辺を、図から除きます。`replay` の結果で `true` になることを証明して（例: `replay_isValid`）`safety` に入れておくと、正当な状態を取りこぼさないことも保証されます。

### コンパイラ側で登録する（組み込みのドメイン）
- `compiler/lakefile.toml` に `[[lean_lib]]`（`srcDir = "../examples/<name>"`）を追加します。
- `compiler/Registry.lean` にエントリを追加します。
  - `safety`: 検証ゲートで必須にする定理。
  - `irDecls`: コードを生成する定義（`initial` も入れると、TS で `export const initial` になります）。
  - `dataDecider := true`。
  - `abstraction`: 有限な抽象状態への写像（`graph --abstract` 用）。
  - `eventSchemas`: イベントスキーマの変更検出用。
- `cd compiler && lake build` を実行します（初めてのときは、先にリポジトリのルートで `scripts/gmp-build.sh` を実行します。ADR-0061）。

## 4. 検証と生成

```sh
domainc verify   --entry Domain.Subscription            # 証明義務の再検査（未解決のゴールを表示）
domainc generate --entry Domain.Subscription --out gen  # TS（default backend）
domainc generate --entry Domain.Subscription --backend verified --out vgen
domainc generate --entry Domain.Subscription --target go   --out ggen
domainc generate --entry Domain.Subscription --target rust --out rgen
domainc generate --entry Domain.Subscription --target python --out pgen
domainc generate --entry Domain.Subscription --arch clean --out app          # 層の構成つき（下の 6 章）
domainc testgen  --entry Domain.Subscription            # Lean の参照意味論から fixture を作る
domainc graph    --entry Domain.Subscription --abstract # 観測した遷移の図（到達可能性は主張しない）
```

Go と Rust の出力について:
- Go（`--target go`）は、`package <ドメイン名の小文字>` の 1 ファイルです。自分のモジュールの中のディレクトリに置けば、そのまま import できます。
- Rust（`--target rust`）は、1 つのモジュールのファイルです。`#[path = "gen/approval.rs"] mod approval;` として取り込むか、`rustc --crate-type lib` でライブラリにします。
- Python（`--target python`）は、1 つのモジュールのファイルです（Python 3.9 以降。ADR-0046）。有限状態機械のエントリには未対応です。
- どれも外部依存はありません（標準ライブラリだけ）。
- Go / Rust / Python の出力は証明の対象外です（`backend` / `emission` は `not_verified`）。`domainc testgen` の fixture（Lean の参照意味論での期待値）と照合して確かめます。Go の `Entries`、Rust の `call_entry` は、fixture と同じ JSON 形式で関数を呼べます。データ付き Decider の `decide` のケースには、初期状態と標本の状態から受理されたコマンドで到達した状態も使います。各段で、状態を作ったコマンドの種類ごとに数を抑えて探索するので、準備に何手もかかるコマンド（予約 → 確定 → 出荷など）も受理のケースが得られます（#174）。Python の `ENTRIES` も同じです。domainc の CI では、TS / Go / Rust / Python のすべての出力を fixture と照合しています。

`domainc-manifest.json` の `verification` が、何が証明済みかを示します。

| 項目 | 意味 |
|---|---|
| `model` | 安全性の定理がカーネル検査と公理監査を通った |
| `ir` | lowering の翻訳検証が通った（`--backend verified` のときだけ検査する）。補助関数は一度だけ検証され、呼び出し元ではその定理を書き換え規則として使う（#114、ADR-0036）ので、`findStock` や `getStock` のような補助関数に分けて書いてよい |
| `backend` | 証明済みの `compile`（`compile_correct`）の出力である（verified backend） |
| `emission` | 常に `not_verified`（TS のテキストの印字と JS エンジンは検証の対象外。ADR-0030） |

`explore` は有限の状態機械のためのコマンドです。データ付き Decider では、案内に従って `graph --abstract` と `testgen` を使います。

## 5. アプリから使う

生成された TS は依存がゼロで、そのままドメイン層として使えます（ADR-0032）。

```ts
import { decide, replay, netRevenue, initial, type Sub, type Command, type Event } from "./generated/subscription.js";

const s: Sub = replay(history);                 // 履歴から状態を復元
const r = decide(s, { kind: "cancel", plan: "basic", day: 24n } as Command);
if (r._tag === "Ok") store.append(id, version, r.value);   // 永続化と並行制御はアプリ側で書く
```

- レコードと enum は `export type`、関数は Lean の引数名を使った位置引数になります。variant は `kind` で判別する共用体になります。
- façade の型と JSON の変換は `encodeEvent(e)` / `decodeEvent(j)` などです（型ごとに生成されます。#165）。値は bigint を含むので、`JSON.stringify(encodeEvent(e))` で保存し、`decodeEvent(JSON.parse(text))` で読み込みます。形式は fixture と同じワイヤ形式で、Go / Rust とも共通です。
- `decode_…` / `encode_…` は、関数の引数と結果の全体をワイヤ形式で扱う低水準の関数です。
- アプリの例: `examples/subscription/app/`（イベントストア、アプリケーションサービス、両 backend でのテスト）。

### Go から使う（#155、ADR-0040）
`--target go` の出力には、TS と同じく名前付きの型と位置引数の façade があります。

```go
import "example.com/app/approval" // 生成した approval.go を置いたパッケージ

s := approval.Replay(history)                                    // State
r := approval.Decide(s, approval.CommandApprove{Id: big.NewInt(1), Approver: big.NewInt(20)})
if r.Ok { /* r.V は []approval.Event。approval.EventApproved などで type switch */ } else { /* r.Err は approval.Error（"selfApproval" など） */ }
```

- レコードは struct（フィールド名の先頭は大文字）、enum は `string` の型と定数（`approval.StatusPending`）、variant は interface とコンストラクタごとの struct です。
- Nat / Int は `*big.Int` です。外部依存はありません（標準ライブラリだけ）。
- façade は変換だけで意味を持たず、検証の対象外です（`emission` と同じく not_verified）。domainc の CI では、testgen の fixture の全ケースを façade 経由でも照合しています。

- イベントを JSON で保存するには `approval.EncodeEvent(e)` と `json.Marshal` を使い、読み込むには `json.Unmarshal`（`any` へ）と `approval.DecodeEvent(j)` を使います（#163）。形式は fixture と同じワイヤ形式で、TS / Rust とも共通です。

### Rust から使う（#156、ADR-0040）
`--target rust` の出力にも façade があります。引数は参照で渡します。

```rust
#[path = "gen/approval.rs"] mod approval;
use approval::{decide, replay, BigInt, Command};

let s = replay(&history);                                         // approval::State
let r = decide(&s, &Command::Approve { id: BigInt::from_i64(1), approver: BigInt::from_i64(20) });
match r { Ok(events) => { /* Vec<approval::Event> */ } Err(e) => { /* approval::Error::SelfApproval など */ } }
```

- レコードは struct（フィールド名は Lean のまま）、Lean の enum と variant は Rust の enum です。
- Nat / Int は、生成コードに同梱した `BigInt` です（外部依存なし）。`BigInt::from(5)`、`{}` での表示、`<` / `==` などの比較が使えます（#164）。リストの引数はスライス（`&[Event]`）で受け取ります。
- JSON との変換は `approval::encode_event(&e).dump()` と `approval::decode_event(&Json::parse(text)?)` です（#163）。

### Python から使う（ADR-0046）
`--target python` の出力にも façade があります。名前は Python の慣習に合わせます（関数・引数・フィールドは snake_case、enum のメンバーは大文字）。

```python
from pgen import subscription as sub   # 生成した subscription.py を置いたパッケージ

s = sub.replay(history)                                   # sub.Sub（frozen な dataclass）
r = sub.decide(s, sub.Command(kind=sub.CommandKind.CANCEL, plan=sub.Plan.BASIC, day=24))
if isinstance(r, sub.Ok):
    ...  # r.value は sub.EventCancelled、sub.EventRefunded(amount=...) などのタプル
else:
    ...  # r.error は sub.Error.NOT_ACTIVE など
```

- レコードと variant のコンストラクタは `@dataclass(frozen=True)`（variant は `EventCharged` のように `<型名><コンストラクタ名>`）、Lean の enum は `Enum` です。
- Nat / Int は `int` です。Result は `Ok(value)` / `Err(error)`、Option は `Some(value)` / `None` です。
- façade は、型ヒントが約束すること（型、Nat が負でないこと）を呼び出しのたびに確かめ、違えば `TypeError` / `ValueError` を送出します。
- JSON との変換は `sub.encode_event(e)` と `json.dumps`、`json.loads` と `sub.decode_event(j)` です。形式は fixture と同じワイヤ形式で、TS / Go / Rust とも共通です。
- 外部依存はありません。`mypy --strict`（Python 3.9 以降）を通ることを、domainc の CI で確かめています。

## 6. クリーンアーキテクチャの構成で生成する（ADR-0047）

`--arch clean` を付けると、生成した純粋関数をドメイン層に置き、その外側の層（ユースケース・ポート・コントローラ・プレゼンタ）を Decider のシグネチャから機械的に生成します。TypeScript と Python に対応しています。フレームワーク・データベースのドライバ・通信は含みません（SQLite のストアは生成します。標準の機能だけを使います）。

```sh
domainc generate --entry Domain.Subscription --arch clean --out app                       # TypeScript
domainc generate --entry Domain.Subscription --arch clean --backend verified --out app    # ドメイン層を verified backend にする
domainc generate --entry Domain.Subscription --arch clean --target python --out sub_app   # Python（出力先がパッケージになる）
```

必要なのは、IR の定義（`ir_decls` / `irDecls`）にある `decide : State → Command → Except Error (List Event)` と `replay : List Event → State` です。

```
app/
  domain/subscription.ts              生成した純粋関数（何にも依存しない）
  application/
    usecases/start_trial.ts           ユースケースごと: InputData・InputPort・OutputData・OutputPort・Interactor
    command_handler.ts                全ユースケースに共通の手順（読む・replay・decide・追記）
    ports/event_store.ts              イベントストアのポート（楽観的並行制御つき）
  adapters/
    controllers/subscription_controller.ts   JSON のリクエスト → InputData → InputPort
    presenters/subscription_presenter.ts     OutputData → ViewModel
    gateways/in_memory_event_store.ts        メモリ上のイベントストア（テストと例のため）
    gateways/sqlite*.ts                      SQLite のストア（下の「SQLite に保存する」）
    plain_json.ts, schema.ts                 リクエストと ViewModel の JSON の変換
  main.ts                             Composition Root
  conformance/adapter_conformance.ts  自分で書いたアダプタを検査する道具（下の「自分のアダプタを検査する」。どの層にも属さない）
```

- **ユースケースの切り方**: コマンドが variant ならコンストラクタごと、enum のフィールド `kind` を持つレコードなら `kind` の値ごと（残りのフィールドが入力）、enum なら値ごと、それ以外は `execute` の 1 つです。
- **依存の向き**: domain ← application ← adapters ← main。内側の層は外側を import しません。
- **型**: 生成した TypeScript は strict の `tsc` を、生成した Python は `mypy --strict`（Python 3.9 以降）を通ります。domainc の CI で、どちらも確かめています。
- **使い方**:

  ```ts
  import { createController } from "./app/main.js";

  const controller = createController();          // 引数なしならメモリ上のイベントストア
  const vm = await controller.startTrial({ aggregateId: "sub-1", plan: "basic", day: 0 });
  // { status: "accepted", aggregateId: "sub-1", version: 1, events: [{ kind: "trialStarted", plan: "basic" }], state: { … } }
  await controller.dispatch("cancel", { aggregateId: "sub-1", plan: "basic", day: "24" });  // ユースケース名で振り分ける
  ```

  ```python
  from sub_app.main import create_controller

  controller = create_controller()
  vm = controller.start_trial({"aggregateId": "sub-1", "plan": "basic", "day": 0})
  ```

- **ViewModel の `status`**:
  - `accepted`: イベント・新しい状態・版
  - `rejected`: ドメインのエラー
  - `conflict`: ほかの書き込みが先に入った（期待した版と実際の版）
  - `duplicate`: 同じ `commandId` のコマンドがすでに適用されている（下の「コマンドの送り直し」）
  - `invalid`: リクエストの形が違う（どのフィールドかをメッセージで示す）
- **リクエストと ViewModel の JSON**: Nat / Int は 10 進の文字列です（リクエストでは、安全な整数なら数値でも受け付けます）。TypeScript と Python で同じ形式です。イベントを自分のアダプタで保存するときは、`main` の `storedEventCodec`（Python は `encode_stored_event` / `decode_stored_event`）を使ってください（ADR-0062。生成する SQLite のストアも、これで保存します。upcast による読み替えも、ここで行います）。ドメインのモジュールの `encodeEvent` / `encode_event`（ワイヤ形式）は、コンストラクタを位置だけで表すので、イベントの型を変えたときに、古いイベントを別のコンストラクタとして黙って読むことがあります。
- **自分で書くもの**: SQLite 以外のデータベースに保存するなら、`EventStore` のポートを実装したアダプタを書き、`createController(store)` / `create_controller(store)` に渡します（SQLite のアダプタは生成されます。下の「SQLite に保存する」）。HTTP などの通信は、コントローラを呼ぶ層として生成物の外に書きます。
- **TypeScript は非同期、Python は同期**です（ポートは、TypeScript では `Promise` を返します）。
- **再生成**: 生成物はすべて `Do not edit` で、仕様を変えたら再生成します。コマンドを削除すると、そのユースケースのファイルも削除されます。生成物以外のファイル（自分で書いたアダプタなど）には触れません。
- **検証の範囲**: 外側の層は配線だけで、業務の規則を持ちません。façade と同じく `not_verified` です。証明が保証する範囲（モデル。`--backend verified` なら IR とバックエンドも）は変わりません。domainc の CI では、同じシナリオを TypeScript と Python のコントローラ経由で実行し、ViewModel が一致することを確かめています。

### Query 側も生成する（CQRS。ADR-0048）
Read Model（イベントの fold）とクエリを登録すると、`--arch clean` が Query 側の層も生成します。登録しなければ、Command 側だけが出ます。

```lean
structure Billing where
  charged : Nat
  refunded : Nat
  charges : Nat

def billingInitial : Billing := { charged := 0, refunded := 0, charges := 0 }      -- 初期値
def billingStep (b : Billing) (e : Event) : Billing := …                            -- ReadModel → Event → ReadModel
def billingNet (b : Billing) : Int := (b.charged : Int) - (b.refunded : Int)        -- クエリ（入力なし）
def billingCovers (b : Billing) (amount : Nat) : Bool := …                          -- クエリ（入力は amount）
```

```toml
ir_decls = [… , "S.billingInitial", "S.billingStep", "S.billingNet", "S.billingCovers"]
projections = ["billing", "S.billingInitial", "S.billingStep"]          # 3 つ組: 名前、初期値、ステップ
queries = ["billing", "S.billingNet", "billing", "S.billingCovers"]     # 2 つ組: Read Model の名前、関数
```

`compiler/Registry.lean` では `projections := [("billing", ``billingInitial, ``billingStep)]`、`queries := [("billing", ``billingNet), …]` と書きます。

- **クエリは関数 1 つが 1 つのユースケース**です。最初の引数が Read Model で、残りの引数が入力になります。
- **追加される生成物**: `application/queries/<クエリ>`、`application/read_models`（型・ストアの組・`Projector`）、`application/ports/read_model_store`、`adapters/gateways/in_memory_read_model_store`。コントローラにはクエリのメソッドが加わります。
- **使い方**:

  ```ts
  const vm = await controller.billingCovers({ aggregateId: "sub-1", amount: 1000 });
  // { status: "ok", aggregateId: "sub-1", position: 6, result: true }
  // コマンドの accepted には readModelsCurrent（Read Model が最新か）が加わります
  ```

  `position` は、Read Model がその集約のイベントを何件まで適用したかです。
- **Read Model は集約ごと**です。複数の集約をまたぐ一覧や検索は対象外です。
- **更新は同期**です。コマンドがイベントを追記すると、同じ流れで Read Model を更新します。クエリは Read Model のストアだけを読みます。
- **更新に失敗したとき**: イベントの追記が成功していれば、コマンドの結果は `accepted` のままです。ViewModel の `readModelsCurrent` が `false` になります（イベントの追記と Read Model の更新は 1 つのトランザクションではありません）。
- **並行した更新**: `ReadModelStore.save(aggregateId, expectedGeneration, expectedPosition, snapshot)` は、Read Model が読んだときの世代と position のままのときだけ保存し、違えば `false` を返します。古い Projection が新しいものを上書きしません。作り直しの前に読んだ値が、作り直しのあとに保存されることもありません（世代。ADR-0059）。自分でアダプタを書くときも、この条件つきの更新を実装してください（下の「自分の Read Model のストアを書き換える」）。
- **追いつき**: Read Model の更新に失敗しても、次の更新のときにイベントストアから不足分を読んで追いつきます。`Projector` の `catchUp(aggregateId)` / `catch_up(aggregate_id)` で、明示的に追いつかせること（再構築）もできます。
- **自分で書くもの**: データベースに置くなら、`ReadModelStore` のポートを実装して `createController(store, readModels)` / `create_controller(store, read_models)` に渡します。イベントを非同期に配信する場合は、配信の層から `Projector.project` を呼びます（配信そのものは生成しません）。
- **証明できること**: Read Model と書き込みモデルの関係を定理として書き、`safety` に登録できます。Subscription では、「どの履歴でも、Read Model の課金・返金の合計は書き込みモデルと一致する」（`billing_matches_state`）を証明しています。これは同じ履歴を読んだときの一致で、Read Model の遅れ（どこまで追いついているか）は証明の対象外です。

### 並行実行についての保証（ADR-0049）
`--arch clean` が生成する手順（読む → `decide` → 版を条件に追記 → Read Model を position を条件に保存）は、Lean でモデル化してあります（`DomainC.Runtime`）。任意の数の処理が任意の順序で動いても、次が成り立つことを証明しています。

- 保存されるイベント列は、常に Decider の正当な履歴である。Decider について証明した不変条件は、ストアの中身にも成り立つ。
- Read Model は、常にイベント列の正当な接頭辞の Projection である（遅れることはあっても、壊れない）。
- Read Model の position は後退しない。
- 邪魔されずに追いつけば、Read Model は最新になる。

故障も入っています（ADR-0051）。処理がどの時点で止まっても（イベントを追記したあと、Read Model を保存する前を含む）、Read Model のストアが空になっても、上の性質は保たれます。どの状態からでも、1 回邪魔されずに追いつけば、Read Model はイベント列全体の Projection に戻ります（`Runtime.recover`）。イベント列そのものが失われる場合は扱っていません。

Read Model が複数あり、追記の通知が遅れる・重複する・順序が入れ替わる・届かない場合も入っています（ADR-0053）。どの Read Model も、常にイベント列の正当な接頭辞の Projection です。2 つの Read Model は矛盾しません（遅れているほうは、進んでいるほうの過去です）。ただし、同じ時点を見ているとは限りません。

イベントを非同期に配信する層を自分で書くときは、通知ごとに `Projector.project(aggregateId, 追記の前の版, 追記されたイベント)` を呼びます。通知は、どんな順序で、何回届いても、届かなくても構いません。Read Model の position に合わない通知は適用されず、その Read Model はイベントストアから追いつきます。

自分のドメインに当てはめるには、`import DomainC.Model.Runtime` して、汎用の定理に Decider と Projection を渡します。

```lean
import DomainC.Model.Runtime

theorem runtime_money_safe {Pid : Type} [DecidableEq Pid] {s : Runtime.Sys Pid Event Billing}
    (r : Runtime.FReachable decider billingProjection s) : Inv (replay s.stream) := by
  rw [replay_eq]
  exact Runtime.freachable_safe Inv (by simp [Inv, decider, initial]) step_preserves r
```

`--arch clean` の manifest には、汎用の定理が `runtime.model.*` として載ります。

**これはモデルについての証明です。** 生成された TypeScript / Python がモデルどおりに動くことは証明していません（シナリオのテストで確かめています）。また、モデルは次を前提にしています。`EventStore` や `ReadModelStore` のアダプタを自分で書くときは、満たすようにしてください（ADR-0054）。

| ストア | 満たすこと | 破れるとどうなるか | 道具の検査（下の節） |
|---|---|---|---|
| イベントストア | 1 回の追記のイベント（とコマンド ID の記録）は、全部が見えるか、何も見えないか。途中で止まっても同じ | イベント列が正当な履歴でなくなり、証明した不変条件が破れる。直す手段はない | `eventStore.allOrNothing`（拒否された追記が何も残さないこと。**途中で止まった場合は検査できない**） |
| イベントストア | 追記は、版が期待どおりのときだけ行う。確認と書き込みは不可分 | 古いデータの上での判定が追記される | `eventStore.conditionalAppend` |
| イベントストア | 版は、イベントの件数に等しい | Read Model の position と合わなくなる | `eventStore.versionCountsEvents` |
| イベントストア | 保存したものは失われない | 復旧できない（真実の源） | `eventStore.durable`（`reopen` を渡したとき） |
| Read Model のストア | 保存は、position が期待どおりのときだけ行う。モデルと position は一緒に保存する | 古い Projection が新しいものを上書きする | `readModelStore.<名前>.conditionalSave` |
| Read Model のストア | 保存は、世代が読んだときのままのときだけ行う。`discard` は世代を 1 つ進める。世代は戻らない（取り除いても、保存先を開き直しても） | 作り直しの前に読んだ処理が、作り直しのあとに壊れた値を保存する | `readModelStore.<名前>.generation`（**`load` が世代とスナップショットを同じ時点で読むことは検査できない**） |
| Read Model のストア | 壊れたら（保存が途中で止まった、など）、検出して作り直す | 追いつきでは直らない（position を信じるため）。**作り直せば直る**（下の「Read Model を作り直す」） | 検出は**検査できない**。作り直しに使う `discard` は `readModelStore.<名前>.discard` |
| 保存先（任意） | イベントのスキーマの指紋を記録し、合わない層を開いた時点で拒否する（ADR-0062） | 拒否されないだけで、版 2・版 3 のイベントは読むときに失敗する（黙って誤って読まない） | `eventSchemas.fingerprints`（`checkEventSchemas` を渡したとき） |
| 保存先（任意） | 版の印のない行・版 2 の行のスキーマを記録し、違う宣言を拒否する（ADR-0065） | それらの行に upcast を適用できない（いまの型で読む） | `eventSchemas.legacy`（`legacyEventSchema` を渡したとき） |

Read Model のストアがどう壊れても、書き込み側（イベント列と、その不変条件）は影響を受けません。

### Read Model をコマンドから切り離して更新する（Dispatcher。ADR-0055）
既定では、コマンドがイベントを追記すると、同じ流れで Read Model を更新します。切り離すには、コントローラを `deferred` で作り、同じストアに対する Dispatcher を別に動かします。

```ts
import { createController, createDispatcher, inMemoryReadModels } from "./app/main.js";

const store = new InMemoryEventStore();            // 実際には、自分のアダプタ
const readModels = inMemoryReadModels();
const controller = createController(store, readModels, "deferred");
const dispatcher = createDispatcher(store, readModels);   // 3 番目の引数にチェックポイントのストア

await controller.startTrial({ aggregateId: "sub-1", plan: "basic", day: 1 });   // accepted, readModelsCurrent: false
await dispatcher.runOnce();   // { changes: 1, checkpoint: 1, current: true }
```

```python
controller = create_controller(store, read_models, "deferred")
dispatcher = create_dispatcher(store, read_models)
dispatcher.run_once()
```

- 1 巡（`runOnce` / `run_once`）は、チェックポイントより後の追記を読み、それが名指す集約の Read Model を追いつかせます。**いつ、何回呼んでも、複数同時に動かしても構いません**（追いつきは冪等で、Read Model は後退しません）。
- 追いつかせられなかった集約があると、チェックポイントはその手前で止まり、結果の `current` が `false` になります。次の巡回でやり直します。途中で止まっても、飛ばすことはありません。
- **定期実行は生成しません。** タイマーやジョブから `runOnce` を呼んでください。
- `deferred` のあいだ、クエリは Dispatcher が追いつかせるまで以前の値を返します（結果の `position` で分かります）。
- **自分でイベントストアのアダプタを書くとき**: `changesSince(sequence)` / `changes_since(sequence)` を実装します。`sequence` より後の追記を、ストア全体の順序で、増える通し番号つきで返します。ある番号までを返したあとで、それより小さい番号の追記が見えるようになってはいけません（Dispatcher が飛ばします）。SQL の自動採番は、確定の順と番号の順が食い違うことがあるので注意してください。
- **Read Model を作り直すとき**: `Projector.rebuild` / `rebuildAll` を使います（下の「Read Model を作り直す」）。Read Model のストアを自分で空にしただけでは、Dispatcher は動きません（新しい追記がないため）。
- チェックポイントのストア（`CheckpointStore`）も、自分のアダプタに差し替えられます。

### Read Model を作り直す（ADR-0058）
Read Model が壊れたとき（position が実際より進んでいる、モデルが違う、保存した行が読めない）、追いつき（`catchUp`）では直りません。保存されている position を信じるからです。捨てて、最初のイベントから作り直します。

```ts
import { Projector } from "./app/application/read_models.js";

const projector = new Projector(stores.events, stores.readModels);
await projector.rebuild("sub-1");      // この集約の Read Model を捨てて、作り直す。true: すべて最新になった
await projector.rebuildAll();          // イベントストアにあるすべての集約。{ aggregates: 12, current: true }
```

```python
projector = Projector(stores.events, stores.read_models)
projector.rebuild("sub-1")
projector.rebuild_all()                # (12, True)
```

- 作り直したあとの Read Model は、イベント列全体の Projection です（モデルで証明しています。`Runtime.rebuild_recovers`。保存されていた値がどう壊れていても成り立ちます）。イベント列には触れません。
- **壊れているあいだに Read Model を読んだ処理が残っていても、構いません。** 作り直しは Read Model の世代を進めます。作り直しの前に読んだ処理の保存は、position が合っていても拒否されます（`Runtime.stale_save_refused`）。その処理は読み直し、作り直したあとの値の上に保存します。作り直しの途中に、ほかの処理の読み書きがどう挟まっても、Read Model は「イベント列のある接頭辞の Projection」であり続けます（`Runtime.discard_then_any_steps`。ADR-0059）。
- ただし、**Read Model の行を直接消す、保存先を空のものに取り替える、といった操作は世代を戻します。** そうするときは、Read Model を読み書きする処理を止めてから行ってください。`rebuild` を使う限り、世代は戻りません。
- 作り直しのあいだ、クエリは「まだ何も適用されていない」状態か、途中の値を返すことがあります（結果の `position` で分かります）。
- 壊れていることの検出は、生成しません。いつ作り直すかは、自分で決めます。
- **イベントを読めない集約は、作り直しません（Read Model を捨てません）。** `rebuild` は、Read Model を捨てる前にイベント列を読みます。読めない（イベントストアが例外を送出する。たとえば、イベントの型を変えた層が、その型では読めない保存済みのイベントを読んだ。ADR-0062）ときは、Read Model を保存されていたまま残し、その例外を送出します。捨ててから失敗して、クエリが「まだ何も適用されていない」状態（`position` 0）を正常な結果として返すことはありません。残った Read Model は、作り直す前の値です（壊れていたなら、壊れたままです）。
- **作り直す前に、イベントを読めるかを確かめられます**（ADR-0062）: `main` の `checkStoredEvents(store)`（Python は `check_stored_events(store)`）は、保存済みのイベントをこの層の読み方（保存の形の版、upcast）ですべて読み、読めない集約を返します。何も書き込みません。
  ```ts
  const check = await checkStoredEvents(stores.events);  // { aggregates: 3, unreadable: [{ aggregateId: "a1", reason: "..." }] }
  ```
  ```python
  check = check_stored_events(stores.events)  # StoredEventCheck(aggregates=3, unreadable=(UnreadableAggregate(aggregate_id="a1", reason="..."),))
  ```
  `unreadable` に載った集約は、この層では作り直せず、コマンドも受け付けません（イベントを読めないため）。イベントストアの `changesSince` が要ります（ないと例外。集約を列挙できないため）。`event_schemas` を宣言したドメインでは、2 つ目の引数に SQLite のストアの `legacyEventSchema` / `legacy_event_schema` を渡すと、結果に版の印のない行・版 2 の行のスキーマと、その決め方が載ります（ADR-0065。下の「以前の版の層が書いたファイル」）。
- **`rebuildAll` は、ある集約で失敗しても、ほかの集約を作り直します。** すべての集約を試したあと、失敗した集約があれば、その ID と最初の例外の内容を含む例外を送出します（Python では `RuntimeError`、最初の例外がその `__cause__`）。失敗した集約の Read Model は、上と同じく保存されていたまま残ります。戻り値（集約の数と、すべて最新になったか）は、失敗がなかったときだけ返ります。
- **自分で Read Model のストアのアダプタを書くとき**: `discard(aggregateId)` / `discard(aggregate_id)` を実装します。その集約の Read Model を、中身を読まずに取り除き、世代を 1 つ進めます。`discard` のないストアでは、`rebuild` は例外を送出します（それ以外の動作は、これまでどおりです。世代はいつも 0 です）。
- `rebuildAll` には、イベントストアの `changesSince` が要ります。

#### 自分の Read Model のストアを書き換える（ADR-0059）
`ReadModelStore` の `load` と `save` の形が変わりました。以前の版に合わせて書いたアダプタは、書き換えが必要です。

| | 以前 | いま |
|---|---|---|
| `load(aggregateId)` | スナップショット、または「なし」 | `{ generation, snapshot }`。`snapshot` は、スナップショットまたは「なし」。「なし」のときも世代を返す |
| `save` | `save(aggregateId, expectedPosition, snapshot)` | `save(aggregateId, expectedGeneration, expectedPosition, snapshot)` |
| `discard(aggregateId)`（任意） | 取り除く | 取り除き、世代を 1 つ進める |

Python では、`load` は `StoredReadModel(generation, snapshot)` を返し、`save` は `save(aggregate_id, expected_generation, expected_position, snapshot)` です。

1. **世代を置く場所を作ります。** 集約ごと、Read Model ごとに整数を 1 つ持ちます。Read Model を取り除いても残る場所に置いてください（スナップショットの行と一緒に消えると、世代が 0 に戻ります）。生成する SQLite のストアは、別の表（`domainc_read_model_generations`）に置いています。記録がない集約の世代は 0 です。
2. **`load` で、世代とスナップショットを同じ時点のものとして返します。** 1 つの文か、1 つのトランザクションで読みます。別々に読むなら、世代を先に読みます（スナップショットを先に読むと、そのあいだに作り直しが入ったとき、古いスナップショットに新しい世代が付きます）。
3. **`save` で、世代と position の両方を比べます。** どちらかが違えば、何も書かずに `false` を返します。比較と書き込みは、これまでどおり不可分にします（SQL なら、1 つのトランザクションの中で読んで比べるか、`UPDATE … WHERE position = ? AND generation = ?`）。`save` は世代を変えません。
4. **`discard` で、スナップショットを取り除き、世代を 1 つ進めます。** この 2 つは不可分にします（途中で止まって「取り除いたが世代はそのまま」になると、守りが効きません）。何も保存されていない集約でも、世代を進めます。
5. **検査の道具を通します**（下の「自分のアダプタを検査する」）。`readModelStore.<名前>.generation` が、2〜4 を検査します。

`load` を呼んでいる自分のコード（クエリを自分で書いた場合など）は、戻り値の `snapshot` を見るように直します。`Projector`・コントローラ・Dispatcher の呼び出し方は変わりません。

### SQLite に保存する（ADR-0057）
`--arch clean` は、SQLite のストア（イベントストア、Read Model のストア、チェックポイントのストア）も生成します。依存は増えません（Python は標準ライブラリの `sqlite3`。TypeScript の生成物は SQLite のモジュールを import せず、接続を受け取ります）。

```ts
import { DatabaseSync } from "node:sqlite";                    // Node 22.13 以降。better-sqlite3 でも同じ形
import { createController, createDispatcher, sqliteStores } from "./app/main.js";

const db = new DatabaseSync("app.db", { timeout: 30000 });     // timeout: ほかの接続の書き込みを待つ時間（ミリ秒）
const stores = sqliteStores(db);                               // 表がなければ作る
const controller = createController(stores.events, stores.readModels);
const dispatcher = createDispatcher(stores.events, stores.readModels, stores.checkpoints);
```

```python
from sub_app.adapters.gateways.sqlite import connect
from sub_app.main import create_controller, create_dispatcher, sqlite_stores

stores = sqlite_stores(connect("app.db"))                      # connect: 表がなければ作る。ほかの接続を 30 秒まで待つ
controller = create_controller(stores.events, stores.read_models)
dispatcher = create_dispatcher(stores.events, stores.read_models, stores.checkpoints)
```

- **上の表の要件の満たし方**: 追記と Read Model の保存は、それぞれ 1 つのトランザクション（`BEGIN IMMEDIATE`）です。版や position の確認と書き込みのあいだに、ほかの書き込みは入りません。イベント、追記の記録、コマンド ID は一緒に書かれ、途中で止まれば何も残りません。
- **接続**: 複数のプロセスや接続から、同じファイルを使えます。Python では、スレッドごとに接続を 1 つ使ってください。busy timeout を設定しないと、ほかの接続が書き込み中のときに、待たずに例外になります。
- **保存の形式**: イベントは、保存の形の版を付けて保存します（ADR-0062）。イベントは、リクエストや ViewModel と同じプレーンな JSON で表します（コンストラクタもフィールドも名前で表す）。
  - `event_schemas` を宣言しないドメインは、版 2 `{"v": 2, "event": ...}` で書きます。`generate --arch clean` は、データ decider のエントリが `event_schemas` を宣言していないと、警告 `W_EVENT_SCHEMAS_MISSING` を出します（エラーにはしません）。宣言しないと、下のスキーマの番号・upcast・指紋がどれも働かないためです。decider のイベントの型を `event_schemas = ["<Module>.Event"]` と宣言してください。型を変える前に宣言しておけば、それまでに版 2 で書いたイベントのスキーマは自動で 1 に決まります（下の「以前の版の層が書いたファイル」）。
  - `event_schemas` を宣言したドメインは、版 3 `{"v": 3, "schema": 1, "event": ...}` で書きます。`schema` は、decider のイベントの型が `event_schemas` の何番目か（1 から）です（例: 出金 3 は `{"v":3,"schema":1,"event":{"kind":"withdrew","amount":"3"}}`）。
  - **イベントの型を変えたとき**: 版 2・版 3 で保存したイベントは、別のコンストラクタとして黙って読まれることはありません。コンストラクタの並べ替えや追加なら、そのまま読めます。コンストラクタやフィールドを消す・名前を変える・分けると、読めずに失敗します。
  - **upcast で読み替える**: 版 3 で保存したイベントは、ADR-0028 の手順でスキーマの版を加えれば、新しい層が読み替えて読みます。古い型を残し（例: `Event`）、新しい型（例: `EventV2`）と upcast の関数 `upcast : Event → EventV2` を書き、互換性の定理（例: `replay (h.map upcast) = replayV1 h`）を証明して、次のように登録します。
    ```toml
    ir_decls = [..., "Acct.upcast"]                 # upcast の関数も生成する
    event_schemas = ["Acct.Event", "Acct.EventV2"]  # decider は EventV2 を使う
    upcasts = ["Acct.upcast_compatible"]
    ```
    層は、スキーマ 1 で保存したイベントを `Event` の形で読み、`upcast` を適用して `EventV2` にします。名前を変えたコンストラクタも、upcast が対応づけていれば読めます。upcast の関数は、定理の主張にある `List.map f` から取り出します。`ir_decls` にないとき、decider のイベントの型が `event_schemas` にないときは、`generate --arch clean` がエラーにします。upcast は 1 対 1（イベント 1 つを 1 つに）に限ります。読み替えたあとは、Read Model を作り直してください（「Read Model を作り直す」）。
  - **読み替えた履歴が正当であることも証明する**（任意。ADR-0062）: 互換性の定理は「読み替えた古い履歴を新しい仕様で replay した状態が、古い仕様の状態と同じ」ことしか言いません。新しい仕様の、正当な履歴（`DataDecider.Valid`）についての定理（`replay_safe` を使った安全性など）を、読み替えた古いイベントにも当てはめるには、**古い仕様で正当な履歴を読み替えると、新しい仕様で正当になる**ことを証明します。古い decider（例: `deciderV1`。古い `decide` と `evolve`）を残し、汎用の定理 `DomainC.DataDecider.upcast_valid_of_commute` を使います。
    ```lean
    theorem upcast_valid (h : List Event) (hv : deciderV1.Valid h) : decider.Valid (h.map upcast) :=
      DataDecider.upcast_valid_of_commute deciderV1 decider upcast id rfl
        (fun s e => by cases e <;> rfl)                      -- evolve が upcast と可換
        (fun s c evs hd => decide_upcast s c evs hd) hv      -- 新しい decide が、古い decide の決定を読み替えて返す
    ```
    ```toml
    upcast_validity = ["Acct.upcast_valid"]   # upcasts と同じ数（隣り合う版ごとに 1 つ）
    ```
    - 条件は、「新しい `decide` が、対応する状態で、古い `decide` の結果を読み替えたものを返す」ことです（`upcast_valid` は、正当な古い履歴で到達する状態だけについて求めます）。コンストラクタの並べ替えや名前の変更なら、コマンドごとの場合分けで証明できます。新しい仕様が、古い仕様の受理していた決定を拒むなら、条件は偽で、証明できません（そのとき、読み替えた古い履歴は新しい仕様の正当な履歴ではありません）。
    - `verify` は、登録した定理を義務 `schema.upcastValid.<定理>` として監査します（汎用の定理 `generic.dataDecider.upcast_valid`・`upcast_safe` も）。定理の主張に `DataDecider.Valid` と、その upcast の `List.map` が現れない定理は、`E_UNRELATED_STATEMENT` で拒否します。数が `upcasts` と違えば `E_SCHEMA` です。
    - 登録しないと、`W_UPCAST_VALIDITY_MISSING` の警告が出ます（エラーにはしません）。
    - 互換性の定理だけでは足りないことは、反例で示しています（`DomainC.DataDecider.upcast_compatible_not_valid`: replay は一致するが、読み替えた履歴は正当でない）。
  - **新しい版の層を動かし始める前に**: `checkStoredEvents` / `check_stored_events`（上の「Read Model を作り直す」）で、保存済みのイベントをすべて読めるかを確かめてください。読めない集約があれば、upcast を足すか、イベントの型の変え方を見直します。
  - **後のスキーマで書いたイベント**（新しい版の層が書いたもの）は、前の版の層では読めずに失敗します。版 3 は、`event_schemas` を宣言しないドメインの層と、以前の版の層でも、読めずに失敗します。
  - **以前の版の層が書いたファイル**（版の印のない行・版 2 の行。ADR-0065）: 版の印のないイベントは版 1（fixture と同じ値の形式。コンストラクタを位置だけで表す）、版 2 のイベントはそのままの形です。どちらも、どのスキーマで書かれたかが値に残っていません。そのまま開けて、追記もできます（1 つのストリームに版が混ざってよい）。
    - `event_schemas` を宣言しないドメインの層は、どちらも decider のいまのイベントの型で読みます。**版 1 のイベントは、イベントの型を変えると、別のコンストラクタとして黙って読まれることがあります**（コンストラクタの並べ替え・途中への追加・分割）。版 2 のイベントは、名前が合わなければ失敗します。
    - `event_schemas` を宣言したドメインの層は、ファイルに記録した**古い行のスキーマ L**（表 `domainc_legacy_event_schema`）の形で読み、upcast を L → … → いまの版の順に適用します。L は、開いたとき（`sqliteStores` / `sqlite_stores`）に、指紋の照合と同じトランザクションの中で、次の順に決めます。
      1. 記録があれば、それを使う。`domainc.toml` の `legacy_event_schema` があって記録と違えば、開くのを拒否する（宣言は記録を変えません）。
      2. 記録がなく、`legacy_event_schema` があれば、それを記録する。
      3. どちらもなく、この層が開く前にファイルが知っていたスキーマが 1 だけ（指紋の記録が版 1 だけ、または記録がなく層の版が 1）なら、L = 1 を記録する。
      4. それ以外で古い行がなければ、L = 0（古い行なし）を記録する。
      5. それ以外は、**開くのを拒否します**（何も記録しません）。例外の文言で `legacy_event_schema` の宣言を求め、古い行（最初の 1000 件）を読めるスキーマを候補として示します。
    - **順序**: 型を変える前に、`event_schemas = ["<Module>.Event"]` を宣言した層で一度ファイルを開いてください。L = 1 が記録され、そのあと型を変えて版を加えた層は、古い行を upcast して読みます。domainc の更新、`event_schemas` の宣言、型の変更を同時に行うと、どのスキーマかが分からないので 5 で拒否されます。そのときは、古い行を書いたときの型の版を宣言します。
      ```toml
      event_schemas = ["Acct.Event", "Acct.EventV2"]
      upcasts = ["Acct.upcast_compatible"]
      legacy_event_schema = 1   # 版の印のない行・版 2 の行は、スキーマ 1（Acct.Event）で書いた
      ```
      `legacy_event_schema` は、`event_schemas` の中の番号（1 から、decider の版まで）です。範囲の外なら、設定の読み込みか `generate` がエラーにします。版 1 と版 2 を別々には宣言できません。
    - **L が誤っていたとき**（宣言する前に型を変えていた、誤った値を宣言した）: 保存済みのイベントは書き換えていないので、記録を直せば読み直せます。層を止め、記録を消して（`DELETE FROM domainc_legacy_event_schema;`）、正しい `legacy_event_schema` を宣言して開き直します。そのあと `checkStoredEvents` で確かめ、Read Model を作り直してください。古い行に 2 つ以上のスキーマが混ざっている（宣言する前に型を変えた）ファイルは、どの L でも一部を読めません。読めない集約は `checkStoredEvents` に載ります。
    - 開いたあとに記録 L = 0 のファイルへ古い行が書き足されたとき（以前の版の層、自分の道具）は、その行を読むときに拒否します。
    - `checkStoredEvents(stores.events, stores.legacyEventSchema)` / `check_stored_events(stores.events, stores.legacy_event_schema)` は、結果に L と決め方（`"recorded"`・`"declared"`・`"inferred"`・`"none"`）を含めます。
    - 自分でアダプタを書くときは任意です。古い行を読むには、`main` の `storedEventCodecFor(L)` / `decode_stored_event(stored, L)` を使います（既定の `storedEventCodec` / `decode_stored_event(stored)` は、宣言した L、なければいまの型で読みます）。記録するなら、`adapters/gateways/sqlite` の `checkEventSchemas` / `check_event_schemas` の 3 つ目の引数と同じことを行ってください（検査の道具の `eventSchemas.legacy` で確かめられます）。
  - **スキーマの指紋**（ADR-0062）: 開いたとき（`sqliteStores` / `sqlite_stores`）に、データベースに記録されたイベントのスキーマの指紋を確かめます。指紋は、`event_schemas` の各版の IR 型の JSON の SHA-256 で、`domainc-manifest.json` の `eventSchemas[].sha256` と同じ値です（`main` の `EVENT_SCHEMA_FINGERPRINTS` に埋め込まれています）。
    - 記録のない版は、記録します（表 `domainc_event_schemas` に、版と指紋を 1 行ずつ。例: examples/approval の層は `version` 1、`sha256` `07f51b873a7571d34c6c2ba11c5cf4c7d77550af0482b6481c8039a9c3c98e5e`（`Approval.Event`）を記録します）。
    - 記録と指紋が違う版があれば、どの版の型が変わったかを示して拒否します（例外。層を動かさないでください）。型を変えるときは、版を加えて upcast を書きます（上の「upcast で読み替える」）。
    - 層の知らない後の版が記録されていれば、拒否します（新しい版の層が使ったファイル）。`event_schemas` を宣言しないドメインの層は、指紋の記録があるファイルを拒否します。
    - 記録のないファイル（指紋を記録する前の版の層が作ったもの）は、そのまま開けて、記録します。
    - 自分でアダプタを書くときは任意です。同じ検査をするなら、`adapters/gateways/sqlite` の `checkEventSchemas` / `check_event_schemas` と同じことを、保存先を開くときに行ってください（検査の道具の `eventSchemas.fingerprints` で確かめられます）。しなくても、版 2・版 3 のイベントは読むときに失敗します（黙って誤って読みません）。
  - Read Model は、リクエストや ViewModel と同じプレーンな JSON で保存します（イベントから作り直せるので、消しても構いません）。表は、TypeScript と Python で同じ定義です（`domainc_events`、`domainc_appends`、`domainc_read_models`、`domainc_read_model_generations`、`domainc_checkpoints`、`domainc_event_schemas`、`domainc_legacy_event_schema`）。
- **以前の版で作ったデータベースファイル**: そのまま使えます。開いたときに、世代の表（`domainc_read_model_generations`。ADR-0059）と、スキーマの指紋の表（`domainc_event_schemas`。ADR-0062）と、古い行のスキーマの表（`domainc_legacy_event_schema`。ADR-0065）が足されます。ほかの表と、保存済みのイベントや Read Model は変わりません。世代の記録がない集約は、世代 0 です。以前の版の層と、いまの版の層を、同じファイルに対して同時に動かさないでください（以前の版は世代を確かめずに保存します）。また、いまの版の層が一度でも書き込んだファイルは、以前の版の層では読めません。いまの版はイベントを版 3（`{"v": 3, "schema": …}`）で書くので、以前の版の層は、読むときに「a stored event has a version or shape this layer does not know」で止まります（黙って誤って読みはしません）。以前の版の層に戻すつもりがあるなら、ファイルのコピーを残してから切り替えてください。
- **確かめてあること**（domainc の CI。検査で、証明ではありません）: 検査の道具のすべてのトレースと検査に合格すること。4 つのプロセスが同時に書いても、イベント列が受理されたコマンドの列にちょうど一致すること。プロセスを、すべての SQL 文の直前で強制終了しても、データベースがモデルの到達できる状態にあり、新しいプロセスが同じコマンド ID で送り直せば、止めなかった場合と同じ結果になること（作り直しの途中で止めた場合を含みます。Read Model が取り除かれていれば、世代は進んでいます）。別のプロセスが壊れた Read Model を読んだあとで作り直しても、そのプロセスの保存は拒否され、Read Model が正しいままであること。以前の版で作ったファイルを開いて、そのまま使えること。
- **TypeScript と Python で同じファイルを使えます。** 片方の言語の層が書いたデータベースを、もう片方の層が開いて、コマンドの実行・クエリ・作り直しを続けられます。結果は、片方の言語だけで実行したときと一致します（domainc の CI で、4 つのドメインについて両方向を確かめています）。保存される値は同じですが、JSON の文字列としての書き方（区切りの空白）は言語で違います。行の文字列をそのまま比べる処理は書かないでください。
- **確かめていないこと**: 電源断や OS のクラッシュ。ネットワーク上のファイルシステム。仕様を変えたあとの、保存済みのイベントの読み方は、1 つの例のドメインで、変更の種類ごとに確かめています（`TestStoredEventShapeChanges`・`TestStoredEventSchemas`）。古い版と新しい版の層を、同じファイルに対して同時に動かす場合は確かめていません。

### コマンドの送り直し（コマンド ID。ADR-0052）
タイムアウトやクラッシュのあと、呼び出し側は結果を知らないまま同じコマンドを送り直します。リクエストに `commandId`（空でない文字列）を付けると、同じ ID のコマンドは高々 1 回だけ適用されます。

```ts
await controller.startTrial({ aggregateId: "sub-1", plan: "basic", day: 1, commandId: "cmd-1" });  // accepted
await controller.startTrial({ aggregateId: "sub-1", plan: "basic", day: 1, commandId: "cmd-1" });  // duplicate
// { status: "duplicate", aggregateId: "sub-1", events: [{ kind: "trialStarted", plan: "basic" }], readModelsCurrent: true }
```

- `duplicate` は、その ID が最初に追記したイベントを返します。何も追記しません。Read Model があれば、このときに追いつかせます。
- `commandId` は省略できます。省略すると、これまでと同じ動作です（送り直しは、そのときの状態でもう一度判定されます）。
- ID は、呼び出し側が 1 つの意図に 1 つ付けます。同じ ID を別の内容に使うと、2 つ目は重複として扱われます。ID は集約ごとに記録します。
- 拒否されたコマンドは記録しません。
- **自分でイベントストアのアダプタを書くとき**: `append` の 4 番目の引数 `commandId` を受け取り、**イベントの追記と同じトランザクションで** ID を記録し、記録済みの ID なら何も追記せずに「記録済み」（そのときのイベントつき）を返します。`findCommand` / `find_command` も実装します。SQL なら、同じトランザクションで `(aggregate_id, command_id)` に一意制約のある行を挿入します。`findCommand` のないストアに `commandId` つきのリクエストが来ると、ユースケースは例外を送出します（黙って二重に適用しないため）。
- モデルでは、どう送り直しても、どうクラッシュしても、1 つの ID の追記が高々 1 回であることを証明しています（`Runtime.applied_at_most_once`）。

### モデルと生成した層の対応を検査する（ADR-0050）
`domainc testgen --runtime` は、上のモデルを実行したトレース（`<stem>.runtime.fixtures.json`）を出力します。2 つの処理の手（読む・コマンド・Read Model の保存）を並べ、各手のあとにストアが持つべき中身（イベント列の版、追記されたイベント、Read Model と position）を記録したものです。

```sh
domainc testgen --entry Domain.Subscription --runtime          # fixtures/subscription.runtime.fixtures.json
```

- トレースを作るのは、Lean で証明したモデルの関数（`Runtime.exec`）そのものです。Decider と Projection には、IR の定義を評価器で動かしたものを使います。`initial` と `evolve` が IR の定義に必要です。
- domainc の CI では、同じトレースを、生成した TypeScript と Python の層（コントローラ、ユースケース、Projector、メモリ上のストア）で実行し、すべての手のあとの状態が一致することを確かめています（ハーネスは `tests/differential/runtime_conformance.mjs` / `.py`）。追記や保存を無条件にする変異が検出されることも確かめています。
- これは検査で、証明ではありません。トレースは標本です。
- 再生するのは、生成物に含まれる道具（`conformance/adapter_conformance`）です。ハーネスはそれを呼ぶだけです。同じ道具で、自分のアダプタも検査できます（次の節）。

### 自分のアダプタを検査する（ADR-0056）
`--arch clean` の生成物には、ストアのアダプタを実行規則のモデルに照らして検査する道具が入っています。データベースのアダプタを書いたら、自分のテストから呼んでください。

1. トレースを作ります（生成物と同じエントリ、同じ仕様から）。

   ```sh
   domainc testgen --entry Domain.Subscription --runtime --out fixtures
   ```

2. 「空のストア一式を新しく作る関数」を渡して、`checkAdapters` / `check_adapters` を呼びます。関数は、トレース 1 本ごと、検査 1 つごとに呼ばれます（毎回、空のデータベースを用意してください）。

   ```ts
   import { readFileSync } from "node:fs";
   import { checkAdapters, type StoreSet } from "./app/conformance/adapter_conformance.js";

   const fixtures = JSON.parse(readFileSync("fixtures/subscription.runtime.fixtures.json", "utf8"));

   async function open(db: MyDatabase): Promise<StoreSet> {
     return {
       events: new MyEventStore(db),
       readModels: { billing: new MyReadModelStore(db, "billing") },   // Read Model があるドメインでは必須
       checkpoints: new MyCheckpointStore(db),                          // 任意
       reopen: async () => open(await db.connectAgain()),               // 任意（同じ保存先を、別の接続で開く）
       close: () => db.close(),                                         // 任意
     };
   }

   const report = await checkAdapters(fixtures, async () => open(await MyDatabase.createEmpty()));
   if (!report.ok) throw new Error(report.messages.join("\n"));
   ```

   ```python
   import json
   from sub_app.conformance.adapter_conformance import StoreSet, check_adapters

   with open("fixtures/subscription.runtime.fixtures.json", encoding="utf-8") as f:
       fixtures = json.load(f)

   def open_stores(db):
       return StoreSet(
           events=MyEventStore(db),
           read_models=ReadModelStores(billing=MyReadModelStore(db, "billing")),
           checkpoints=MyCheckpointStore(db),
           reopen=lambda: open_stores(db.connect_again()),
           close=db.close,
       )

   report = check_adapters(fixtures, lambda: open_stores(MyDatabase.create_empty()))
   assert report.ok, "\n".join(report.messages)
   ```

3. 結果（`Report`）を見ます。`ok` は、トレースの差分がなく、失敗した検査がないことです。`checks` に、検査ごとの `passed` / `failed` / `skipped` と理由が入ります。`skipped` は合格ではありません。何が検査されなかったかを確かめてください。

- **検査すること**: トレースの再生（`traces`。生成した層を自分のストアの上で動かし、各手のあとのストアの中身をモデルと照合する）と、上の表の要件ごとの検査（ストアを直接呼ぶ。同時の書き込みは、6 つの書き手で起こす）。コマンド ID（`eventStore.commandIds`）、追記の一覧（`eventStore.changes`）、チェックポイント（`checkpointStore.roundTrip`）も検査します。
- **`checkEventSchemas` / `check_event_schemas` を渡すと**（任意。ADR-0062）: 保存先がイベントのスキーマの指紋を記録し、合わない指紋（型の変わった版、知らない後の版）を、何も記録せずに拒否することを検査します（`eventSchemas.fingerprints`）。層の指紋（`main` の `EVENT_SCHEMA_FINGERPRINTS`）から始め、開き直したあとも記録が残ることを確かめます（開き直しそのものが拒否されてもよい）。渡さないと `skipped` です。
- **`legacyEventSchema` / `legacy_event_schema` を渡すと**（任意。ADR-0065）: 層の指紋と、`legacy_event_schema`（なければ `undefined` / `None`）を受け取り、`checkEventSchemas` と同じく照合したうえで、版の印のない行・版 2 の行のスキーマを返します（記録がなければ決めて記録します）。新しい保存先で、層の版が 1 だけなら 1、2 以上なら 0（古い行なし）を返すこと、記録と同じ宣言を受け入れ、違う宣言を拒否して記録を変えないこと、開き直しても記録が残ることを検査します（`eventSchemas.legacy`）。`event_schemas` を宣言しないドメインでは、何も返さないことを確かめます。生成する SQLite のストアでは、`(fingerprints, declared) => checkEventSchemas(db, fingerprints, { declared, fits: () => false })` を渡します。渡さないと `skipped` です。この検査だけを実行するには `checkLegacyEventSchema(subject)` / `check_legacy_event_schema(subject)` を使います。
- **`reopen` を渡すと**: 耐久性の検査を行います。同時の書き込みの検査は、書き手ごとに開き直したストア（別の接続）で行います。データベースのアダプタでは、渡してください。渡さないと、1 つの接続の中の排他しか検査されません。
- **トレースに必要なもの**: イベントストアの `findCommand`、Read Model があれば `changesSince` と、Read Model のストアの `discard`（トレースが Read Model を消し、壊して作り直すため）。以前の版で渡していた `clearReadModels` / `clear_read_models` は要らなくなりました（Read Model を消す手は、道具が `discard` を呼んで行います）。ないと、トレースは再生されず、`traces` が `failed` になります（要件ごとの検査は行います）。
- **検査できないこと**: 書き込みの途中で処理が止まったときに何が残るか（`discard` が途中で止まった場合を含みます）。`load` が、世代とスナップショットを同じ時点で読んでいるか。壊れた Read Model を検出できるか。`changesSince` が、あとから小さい番号を見せないか（並行するトランザクションの確定の順）。電源断のあとに残るか。これらは、アダプタごとに確かめてください。
- **これは検査で、証明ではありません。** 合格しても、要件を満たす保証にはなりません。Python の同時の書き込みの検査は、スレッドを使います。ストアは、複数のスレッドから呼べるか、`reopen` で別の接続を返せる必要があります。
- 道具は実行時の依存を増やしません。本番のコードからは import しないでください（どの層も `conformance/` に依存しません）。

### 生成の所要時間を調べる

`domainc generate --backend verified --timings` で、段階ごと・定義ごとの所要時間（ミリ秒）を標準エラーに表で出します。`--timings-json FILE` で同じ内容を JSON でも書き出します。verified の生成では、多くの場合 `translation validation: tv <定義名>` が大半を占めます（#184）。定義ごとの翻訳検証は並行して走ります（#231）。`translation validation: tv <定義名>` は、その定義の検証を始めてから証明がすべて終わるまでの時間で、ほかの定義と重なるため、足し合わせても全体にはなりません。翻訳検証全体の経過時間は `translation validation: total (elapsed)` です。

### 翻訳検証の結果のキャッシュ（#211、ADR-0043）
`domainc generate --backend verified` は、翻訳検証（`translation validation: tv … / e2e …`）が成功すると、その検証ソースをキャッシュに保存します。同じ入力でもう一度生成すると、検証ソースの elaborate を省きます。reservation では、生成時間の大半がこの部分です。

- **毎回行うこと:** 仕様のビルド（カーネル検査）、model gate の公理監査（`sorry` はここで拒否されます）、compile_correct の監査、lowering と emission、emit した IR と検証した IR の照合。キャッシュに当たっても、翻訳検証の定理のカーネル検査と公理監査も毎回行います
- **キャッシュに当たったときに省くもの:** タクティクによる証明の探索だけです（#217）。キャッシュには、前回の elaborate で得た証明項（`<鍵>.proofs`）が入っています。キャッシュに当たると、次をすべて行います
  - 検証ソースのタクティクで証明した定理を同じ主張の axiom にしたソースから、主張を今回 elaborate する（この axiom は照合だけに使い、証明の検査には使いません）
  - キャッシュの証明項をカーネルに検査させ、公理監査を行う
  - キャッシュの宣言が、今回の主張・定義と完全に一致することを確かめる
  
  どれかに失敗すれば、警告を出して普通に検証し直します
- **キャッシュに当たる条件:** 鍵が完全に一致し、worker が今生成した検証ソースが保存されたものと一致し、上の再検査に通ったときだけです。鍵は次の入力の sha256 です
  - 設定されたすべてのドメインのソース
  - `domainc.toml` の全文（コメントを含む）
  - domainc と worker のバイナリ
  - コンパイラの `.olean` すべて（公理の許可リストを含む）
  - `lean-toolchain` と `lean --version`
  - entry・target・backend などの引数
- **出力:** キャッシュの有無で、manifest と生成コードはバイト単位で同じです
- **見分け方:** 標準エラーに次のどれかが出ます。`<鍵>` はエントリのファイル名（`<鍵>.json` と `<鍵>.proofs`）でもあります
  - `translation validation: reused from cache, proofs re-checked by the kernel (key <鍵>)`
  - `validated (cache miss, key <鍵>)`
  - `not reached (cache key <鍵>)`
  
  `--timings` では、キャッシュに当たると `translation validation: cached proofs re-checked (statements, kernel, audit)` と、その内訳（主張・読み込み・カーネル検査・監査）の行になります
- **置き場所:** `$DOMAINC_CACHE_DIR`。なければ `<ユーザーのキャッシュディレクトリ>/domainc/tv` です（macOS は `~/Library/Caches/domainc/tv`、Linux は `~/.cache/domainc/tv`）。0700 のディレクトリと 0600 のファイルで作ります
- **無効化:** `--no-cache` を付けるとキャッシュを読まず、書きません。`domainc cache clean` は、キャッシュディレクトリの中のエントリ（`<64 桁の 16 進>.json` と `.proofs`）だけを消し、ほかのファイルには触れません

**信頼の前提:** キャッシュの中身は信頼していません。証明項はカーネルが毎回検査し、主張は毎回 elaborate し直すので、エントリを偽造しても偽の検証結果は通りません。ただし、意図して作られた不正な証明ファイルによって、worker が異常終了する可能性はあります（その場合も生成は失敗するだけです）。そのため、キャッシュディレクトリは本人だけが書ける場所に置いてください。domainc は次の場合にキャッシュを使わず、警告を出して検証し直します。
- ディレクトリがシンボリックリンクである
- ディレクトリを本人が所有していない
- group または other が書ける

複数の人で共有するディレクトリや CI 間で共有する場所は、`DOMAINC_CACHE_DIR` に指定しないでください。

**トラブルシュート**
- **`warning: cached proofs not used (validating again): …`:** キャッシュの証明項が再検査に通りませんでした（主張の不一致、カーネルの拒否、監査、読めないファイルなど）。検証し直して、成功すれば上書きします。頻繁に出る場合は報告してください
- **`warning: translation-validation cache entry not used (validating again): … corrupt / fails its checksum / does not belong …`:** エントリが壊れているか、書き換えられています。検証し直して、成功すれば正しいエントリで上書きします。何度も出るなら、ディスクやほかのツールがファイルを書き換えていないか確かめ、`domainc cache clean` で消してください
- **`warning: … cache directory is not private: … writable by group or others`:** `chmod 700 <ディレクトリ>` で権限を直すか、別の `DOMAINC_CACHE_DIR` を指定してください
- **`warning: translation-validation cache off: …`:** 鍵の入力（worker、`.olean`、`lean --version` など）を読めませんでした。キャッシュなしで生成は続きます。`domainc doctor` でツールチェーンを確かめてください
- **同じつもりなのにキャッシュに当たらない:** 鍵には `domainc.toml` のコメントや、entry 以外のドメインのソースも入ります。コンパイラを再ビルドすると worker のハッシュが変わります。どれかが変わっていないか確かめてください
- **`the inputs of generation … changed while it ran`:** 生成中にソースや設定が書き換えられました。結果は公開していません。もう一度実行してください
- **キャッシュを疑うとき:** `--no-cache` で生成し直し、manifest と生成コードを比べてください。キャッシュの有無で違いがあれば不具合なので、報告してください
- **キャッシュに当たったのに速くならない・時間がぶれる:** キャッシュに当たっても、主張の elaborate とカーネル検査は毎回行います（reservation では、負荷の低いときにそれぞれ 4〜6 秒。2 つは並行して走ります）。どちらも CPU を使う処理なので、ほかのビルドやテストが走っていると、キャッシュの有無にかかわらず時間が伸びます。計測では、負荷平均が 約 7 のときにキャッシュありが中央値 10.3 秒でしたが、CPU を使い切るプロセスを 20 本並行させた（負荷平均 50〜67）ときには 22.3 秒でした（#227）。キャッシュなしも同じように伸びます（22.2 秒 → 53.4 秒）。見分け方は次のとおりです
  - `--timings` で、`translation validation: tv …` / `e2e …` の行がなく、`re-check: kernel check of the cached proofs` の行があれば、キャッシュは効いています。伸びているのが re-check の各行なら、原因はマシンの負荷です
  - キャッシュの有無を比べるときは、1 回ずつではなく、交互に数回測った中央値で比べてください。1 回ずつ測ると、その間に負荷が変わって差が崩れます
  - `scripts/user-smoke.sh` の METRICS には、キャッシュなし・ありのそれぞれに、内訳と測ったときの 1 分間の負荷平均（`load`）が出ます

## よくあるつまずき

| 症状 | 対処 |
|---|---|
| `E_PROJECT_LEAN_NOT_TRUSTED` | `domainc.toml` に `[trust] run_project_lean = true` を書く（信頼できるリポジトリでだけ） |
| `E_ARCH`（generate --arch clean） | `decide : State → Command → Except Error (List Event)` と `replay : List Event → State` を IR の定義に入れる。対応する target は typescript と python。Read Model を登録した場合は、初期値が定数、ステップが `ReadModel → Event → ReadModel`、クエリの最初の引数が Read Model で、どれも IR の定義に入っていること |
| `E_NO_MACHINE`（explore / graph） | データ付き Decider では `graph --abstract`（`abstraction` を登録）と `testgen` を使う |
| `W_IR_NOT_VALIDATED` | 翻訳検証が失敗し、`ir` は `not_verified` のまま。メッセージの先頭に失敗した定義名（`failed for …`）、続いて未解決のゴールが出る。同じ内容が manifest の `diagnostics` にも残る（#175）。安全側の失敗なので、誤って verified と表示されることはない |
| `W_TESTGEN_COVERAGE`（testgen） | 列挙したコマンドでは、受理される `decide` のケースが見つからなかった。探索は有界（深さ 6、各段でコマンドの種類ごとに 2 状態、最大 256 状態）で、見つからないことは「受理されない」ことの証明ではない。必要なら自分のテストで受理の経路を書く |
| 証明が heartbeat の上限を超える | `decide` 全体を `repeat' split` しない（`docs/proof-recipe.md`） |
| `library constant … is not in the allow-list` | 許可リスト外の関数。上の「書けるもの」で書き直す |
| 他の集約やデータベースを見ないと判断できない規則がある | `decide` からは問い合わせられない。事実をコマンドのフィールドとして渡すか、制約を集約にする（上の「集約の境界と、集約をまたぐ規則」。ADR-0064） |
