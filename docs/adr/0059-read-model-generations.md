# ADR-0059: Read Model の世代番号（作り直しの前に読んだ処理の保存を拒否する）

- 状態: Accepted
- 関連: ADR-0058（作り直し。「壊れたスナップショットの書き戻しを仕組みで防ぐか」を未決にしていた）、ADR-0054（壊れた Read Model）、ADR-0048（Read Model のストアのポート）、ADR-0049 / ADR-0051（モデル、障害）、ADR-0056（検査の道具）、ADR-0057（SQLite のアダプタ）

## 背景
`Projector.rebuild`（ADR-0058）は、Read Model を捨てて、最初のイベントから作り直す。作り直した直後の値は正しい（`rebuild_recovers`）。しかし、**壊れているあいだに Read Model を読んだ処理**が残っていると、その処理は作り直しのあとで保存に成功し、壊れた値が戻ることがあった（ADR-0058 の反例 `damaged_snapshot_survives_rebuild`）。

原因は、保存の条件が position だけだったことにある。作り直しの前に読んだスナップショットと、あとに読んだスナップショットは、position が同じになりうる。position だけでは、両者を区別できない。ADR-0058 は、これを「利用者が、そういう処理を止める」ことにして、仕組みで防ぐかどうかを未決にしていた。

## 決定
### Read Model は世代番号を持つ
- 集約ごと、Read Model ごとに、**世代番号**（0 から始まる整数）を持つ。
- `discard` は、Read Model を取り除き、**世代を 1 つ進める**。
- `load` は、世代と、その世代で保存されたスナップショット（なければ「なし」）を返す。
- `save` は、**読んだときの世代と position の両方**が、保存されているものと一致するときだけ保存する。どちらかが違えば、何も保存せずに `false` を返す。
- 世代は戻らない。取り除いても、世代は残す（そのために、取り除いたあとも世代を覚えておく場所が要る）。

作り直しの前に読んだ処理は、古い世代を持っている。作り直しで世代が進むので、その処理の保存は、position が合っていても拒否される。処理は読み直す（生成した Projector は 3 回まで読み直す）。読み直せば、作り直したあとの値を得る。

### ポートの変更（互換性がない）
`ReadModelStore` の `load` と `save` の形を変える。自分でアダプタを書いている利用者は、書き換えが必要である。

変更前（TypeScript。Python も同じ形）:

```ts
load(aggregateId: string): Promise<ReadModelSnapshot<M> | undefined>;
save(aggregateId: string, expectedPosition: number, snapshot: ReadModelSnapshot<M>): Promise<boolean>;
discard?(aggregateId: string): Promise<void>;   // 取り除く
```

変更後:

```ts
interface StoredReadModel<M> {
  readonly generation: number;                           // discard された回数
  readonly snapshot: ReadModelSnapshot<M> | undefined;   // この世代でまだ何も保存されていなければ undefined
}
load(aggregateId: string): Promise<StoredReadModel<M>>;
save(aggregateId: string, expectedGeneration: number, expectedPosition: number, snapshot: ReadModelSnapshot<M>): Promise<boolean>;
discard?(aggregateId: string): Promise<void>;   // 取り除き、世代を 1 つ進める
```

- `ReadModelSnapshot`（モデルと position）は変えない。
- `discard` は任意のままである。`discard` のないストアは、世代がいつも 0 で、作り直しができない（これまでと同じ）。
- `discard` の形は変わらないが、意味が変わる（世代を進める）。
- `load` が返す世代とスナップショットは、**同じ時点のもの**でなければならない。別々に読むなら、世代を先に読む（スナップショットを先に読むと、そのあいだに作り直しが入ったとき、壊れたスナップショットに新しい世代が付く）。
- ほかのポート（`EventStore`、`CheckpointStore`）と、`Projector` の公開の操作（`project`・`catchUp`・`rebuild`・`rebuildAll`）の形は変えない。

### 世代を数にした理由、集約ごとにした理由
- 数（増えるだけ）にしたのは、「戻らない」ことを要件として書け、道具で検査できるからである。乱数の印でも区別はできるが、検査できる性質が弱くなる。
- 集約ごとにしたのは、ある集約の作り直しが、ほかの集約の保存を拒否させないためである（Read Model ごとに 1 つの世代にすると、1 つの集約を作り直すたびに、全集約の実行中の保存が拒否される）。

### Read Model の消失は、`discard` と同じものとして扱う
モデルの障害 `loseReadModel`（ADR-0051。「ストアが消された、または作り直しの途中」）は、`discard` と同じ手にした（Read Model が初期値・position 0 に戻り、世代が進む）。これまでは世代がなかったので、区別がなかった。

- 消失のあと、消失の前に読んだ処理の保存は拒否される（これまでは、position が 0 なら受理されていた）。壊れていないスナップショットなら受理しても害はないが、ストアには壊れているかどうかが分からないので、区別しない。
- **行を直接消す、空のストアに取り替える、といった操作は、世代を戻す。** これはモデルの外である。そうするときは、Read Model を読む処理を止めてから行う。生成したストアを通す限り（`discard`・`rebuild`）、世代は戻らない。

### モデルと定理
`DomainC.Runtime` の `Sys` に世代（`gen`）を、各処理の持ち物（`Local`）に「スナップショットを読んだときの世代」（`seen`）を加えた。複数の Read Model のモデル（`MSys`）も同じである。

- `readSnap`: スナップショットと一緒に世代を読む。
- `save`: position と世代の両方が一致するときだけ保存する。
- `loseReadModel`: Read Model を初期値に戻し、世代を進める。
- `Corrupt`（保存された Read Model が任意の値になる）は、世代を変えない。

これまでの定理は、そのままの文で成り立つ（`reachable_inv`・`freachable_inv`・`catch_up`・`recover`・複数の Read Model の定理・コマンド ID の定理・`scrub_recovers`・`rebuild_recovers`・`rebuild_creachable` など。証明だけを直した）。新しい定理は次のとおり。

| 定理 | 内容 |
|---|---|
| `stale_save_refused` | 作り直しのあと、**ほかのどの処理の保存も拒否される**（その処理が何を持っていても、position が何であっても）。読み直すまで続く |
| `rebuild_restores_inv` | 作り直しのあと、**ほかの処理のスナップショットについての仮定なしで**、不変条件 `Inv` が成り立つ。ただし、古い世代のスナップショット（どの保存にも使えない）を忘れた系（`live`）についてである（下の「主張の範囲」） |
| `rebuild_liveInv` | 同じことを、系そのものについて述べた形。`LiveInv` は、`Inv` のうちスナップショットの条件を「いまの世代のスナップショット」だけに課したもの |
| `FStep.liveInv` | モデルのどの手も、どの障害も、`LiveInv` を保つ |
| `discard_then_any_steps` | **壊れた Read Model を捨てたあとは、何がどの順で起きても** `LiveInv` が成り立つ。作り直す処理の「読む・読む・保存」のあいだに、ほかの処理の手（読む、追記する、捨てる前から持っていたものを保存する、クラッシュ、もう一度捨てる）がいくつ挟まってもよい |
| `LiveInv.read_model` / `LiveInv.catch_up` | `LiveInv` のもとで、Read Model は正当な接頭辞の Projection である。邪魔のない追いつき 1 回で、イベント列全体の Projection になる（古い世代を持つ処理が行ってもよい。読み直すため） |
| `damaged_snapshot_refused_after_rebuild` | ADR-0058 の反例と同じ筋書きで、保存が拒否され、Read Model が Projection のままであること。読み直したあとの保存は受理され、正しい値になる |
| `same_generation_admits_damaged_snapshot` | 世代を進めることが必要である。同じ筋書きで、世代を進めずに正しい値を置き直すと、壊れたスナップショットの保存が受理される（反例） |

ADR-0058 の `damaged_snapshot_survives_rebuild` は、世代を入れたモデルでは成り立たない。上の 2 つに置き換えた。`rebuild_restores_inv` は、仮定 `hs`（ほかの処理のスナップショットが正しい）を外した。

`sorry` はない。公理は `propext`・`Quot.sound` だけである（2 つの筋書きの定理と `LiveInv.read_model` は公理なし）。`--arch clean` の manifest に `runtime.model.*` として載る。

### 生成する層
- ポート、メモリ上のストア、SQLite のストア、`Projector`（読んだ世代を保存に渡す）、クエリのインタラクタ、検査の道具を、TypeScript と Python の両方で変えた。
- `Projector.rebuild` の手順は変わらない（すべてのストアで `discard` し、追いつく）。

### SQLite: 表を 1 つ足す。すでにあるファイルはそのまま使える
世代は、新しい表 `domainc_read_model_generations(name, aggregate_id, generation)` に置く。`domainc_read_models` の形は変えない。

- `discard` は、1 つのトランザクションで、`domainc_read_models` の行を読まずに消し、世代の行を 1 つ進める（なければ 1 で作る）。
- `save` は、1 つのトランザクションで、世代と position を比べ、行を書く。
- `load` は、1 つの文で、世代とスナップショットを読む。
- **すでにあるデータベースファイル**: 表は `CREATE TABLE IF NOT EXISTS` で作るので、開いたときに新しい表が足される。世代の行がない集約は、世代 0 である。保存済みの Read Model は、そのまま読める。移行の手順は要らない。
- 古い版の層（世代を見ない）と新しい版の層を、同じファイルに対して同時に動かしてはいけない。古い版は世代を確かめずに保存する。

`domainc_read_models` に列を足す案は採らなかった。取り除いたあとも世代を残すには行を残す必要があり、`data` 列（`NOT NULL`）の意味が変わる。すでにあるファイルには `ALTER TABLE` が要る。

### トレース
- `loseReadModel` の手は、道具が各ストアの `discard` を呼んで行う（これまでは、利用者が渡す `clearReadModels` を呼んでいた）。`StoreSet` から `clearReadModels` / `clear_read_models` を除き、それを検査していた `readModelStore.<名前>.clear` も除いた（検査していたのはテスト用の関数で、ポートの要件ではなかった。消失の扱いは、`discard` と世代の検査が受け持つ）。
- `damageReadModel` の手は、世代を変えずに、保存されている値を書き換える（道具が、いまの世代と position を読んで `save` する。これまでは `discard` してから `save` していた）。
- Read Model があるエントリのトレースの末尾に、8 手を加えた（1 本 33 手 → 41 手）。
  1. `damageReadModel`: position はイベント列の終わり、モデルは初期値にする。
  2. 処理 1 が、壊れた Read Model を読む。
  3. 処理 0 が `rebuild` する。
  4. 処理 0 が、受理されるコマンドを 1 つ実行する（イベントが増える。受理されるコマンドがないトレースでは、拒否されて増えない）。
  5. 処理 1 が、イベント列を読む。
  6. 処理 1 が保存する。**position は合うが、世代が古いので拒否される**（期待値は、Projection のまま）。
  7. 処理 1 が、Read Model を読み直す。
  8. 処理 1 が保存する（受理され、イベント列全体の Projection になる）。
- トレースのファイルに、`staleSavesRefused`（保留のイベントがあり、position は合い、世代だけが違って拒否された保存の数）を加えた。0 でないことを e2e で確かめる。

**これまでの 33 手の期待値が、一部変わる。** 手の並び（操作、処理、コマンド）は変わらない。変わるのは、`loseReadModel` のあとの期待値である。消失で世代が進むので、消失の前に読んだ処理の保存（position 0 どうしで、これまでは受理されていた）が拒否される。Subscription・Tricky・Meter では、24 本のうち 3 本、792 手のうち 27〜32 手の期待値が変わった（Read Model のないエントリは 0 手）。生成した層も同じように動く（トレースは一致する）。

## 検証
- `lake build`、公理の監査（manifest の obligation として `proved`）。
- e2e `TestRuntimeConformance`（Subscription・Approval・Tricky・Toggle・Meter。TypeScript と Python）:
  - メモリ上のストアが、全トレース（Read Model があるエントリは各 24 本・984 手）と全検査に合格する。`readModelStore.<名前>.generation` を含む。
  - 生成コードの変異が、トレースで検出される（メモリ上のストアが世代を比べない／`discard` が世代を進めない／Projector が読んだ世代を渡さない。両言語）。
  - 要件を破るアダプタが、道具で検出される: 世代を無視する（`readModelStore.*.generation`・`traces`・`layers.rebuild` の 3 つで失敗）、`discard` が世代を進めない（`generation`・`traces`）、何も保存されていない集約では世代を進めない（`generation`）。
- e2e `TestSqliteAdapters`（Subscription・Tricky・Toggle。TypeScript と Python）:
  - SQLite のストアが、道具の全トレースと、外から行える全検査に合格する（世代が、開き直したあとも残ることを含む）。
  - **別のプロセス**（`sqlite_processes stale`）: SQL で Read Model を壊す（position はイベント列の終わり、モデルは以前のもの）。別のプロセスがそれを読み、保存の前で止まる。元のプロセスが `rebuild` し、Read Model を更新しない追記を 1 つ行う。別のプロセスが再開し、持っていたスナップショットの上に保存しようとする。position は保存されているものと一致する（テストが確かめる）が、保存は拒否され、Read Model は作り直した値のままである。そのあとの追いつきで、イベント列全体の Projection になる。競合のタイミングには依存しない（ファイルで順序を決めている）。
  - **強制終了**（`sqlite_processes crash`）: コマンドのあとに `rebuild` を加えた。すべての SQL 文の直前で止めても、「Read Model が取り除かれているのに、世代が進んでいない」状態にならない。`discard` をトランザクションなしにする変異が、ここで検出される。
  - **以前の版のファイル**（`sqlite_processes legacy`）: 世代の表がないファイル（以前の表の定義で作り、コマンドで埋めたもの）を開く。表が足され、保存済みのイベントと Read Model がそのまま読め（世代 0）、続きのコマンド・`rebuild`（世代 1）・`rebuildAll` が動き、作り直しの前に読んだ値の保存が拒否される。
  - SQLite の `save` が世代を比べない変異、`discard` が世代を進めない変異が、道具と `stale` の両方で検出される。
- 同時の書き込み、SQL で壊してからの作り直しのテストは、これまでどおり通る。

## 主張の範囲
- 定理はモデルについてのものである。生成した層がモデルどおりに動くことは、トレースで**検査**している（証明ではない）。
- **`rebuild_restores_inv` は、系そのものについての `Inv` ではない。** 作り直しの前に壊れた Read Model を読んだ処理は、作り直しのあとも、そのスナップショットを手元に持っている。`Inv` は「どの処理のスナップショットも正しい」ことを含むので、系そのものについては成り立たない。成り立つのは、保存に使えないスナップショット（古い世代）を除いた `LiveInv` と、それを忘れた系（`live`）についての `Inv` である。利用者から見て変わるのは、「壊れた値は保存されない」ことである。
- **作り直しの途中にほかの処理が動く場合**: 安全性は証明した（`discard_then_any_steps`。捨てたあとは、何がどう挟まっても Read Model は正当な接頭辞の Projection）。**活性は証明していない**: ほかの書き手が保存し続けると、作り直す処理の保存は拒否されうる（生成した `rebuild` は 3 回まで読み直し、追いつけなければ `false` を返す）。そのときも Read Model は壊れてはおらず、邪魔のない追いつき 1 回で最新になる（`LiveInv.catch_up`）。
- 保存された Read Model が、捨てたあとで**もう一度壊れる**場合（`Corrupt`）は、`discard_then_any_steps` の範囲外である。もう一度作り直す。
- **世代そのものが壊れる・戻る場合は、モデルの外である。** 行を直接消す、空の保存先に取り替える、世代の記録を書き換える、など。
- `load` が、世代とスナップショットを同じ時点で読むことは、アダプタへの要件である。道具では検査できない（競合を外から起こせない）。
- `discard` が途中で止まったときに「取り除いたが世代はそのまま」にならないことも、道具では検査できない。SQLite のストアについては、プロセスを止めるテストで確かめた。
- 以前の版の層と、いまの版の層を同時に動かした場合は、検査していない。

## 未決の事項
- 世代を、クエリの結果（`position` と並べて）や ViewModel に出すか。いまは出していない。
- `Corrupt` が世代も壊す場合を、モデルに入れるか（いまは「世代は壊れない」が前提）。
- 作り直しの活性（邪魔され続けても終わること）を、公平性の仮定を置いて証明するか。
- ADR-0058 から引き継ぐもの: 作り直しのあいだ、クエリに古い値を返し続ける方式。`rebuildAll` を Dispatcher の操作としても用意するか。

## 対象外（後回し）
- Read Model の定義を変えたときの移行（世代は、定義の版ではない）。
- 取り除いたあとに残る世代の記録の掃除（集約ごとに 1 行が残る）。
