# ADR-0058: Read Model を作り直す操作

- 状態: Accepted
- 関連: ADR-0054（壊れた Read Model は追いつきでは直らない。「作り直しを生成する層の操作にするか」を未決にしていた）、ADR-0049 / ADR-0051（モデル、復旧）、ADR-0050 / ADR-0056（トレースと検査の道具）、ADR-0057（SQLite のアダプタ）、ADR-0048（Read Model のストアのポート）

## 背景
追いつき（`Projector.catchUp`）は、保存されている position を信じる。Read Model が壊れている（position が実際より進んでいる、モデルが違う、行が読めない）と、追いつきは「保留なし」と判断して何もしない。これは証明済みである（`corrupt_position_defeats_catch_up`）。直すには、Read Model を捨てて、最初のイベントから作り直す。これまで、捨てる手段はアダプタごとの仕事で、生成する層には操作がなかった。

## 決定
### ポート: `discard` を加える（任意）
`ReadModelStore` に、`discard(aggregateId)` を加える。その集約の Read Model を、中身が何であっても取り除く（そのあと `load` は「なし」を返し、position 0 を期待する保存が受理される）。
- **任意のメソッドである**（`findCommand`・`changesSince` と同じ扱い）。`discard` のないストアは、これまでどおり使える。作り直しだけができない。既存のアダプタは壊れない。
- 生成するメモリ上のストアと SQLite のストアは、`discard` を持つ。SQLite では、行を読まずに削除する（読めない行も消せる）。

### 操作: `Projector.rebuild` と `rebuildAll`
- `rebuild(aggregateId)` / `rebuild(aggregate_id)`: すべての Read Model のストアで `discard` し、追いつく。すべての Read Model が最新になったかを返す。`discard` のないストアがあれば、何も捨てる前に例外を送出する。
- `rebuildAll()` / `rebuild_all()`: イベントストアが列挙する（`changesSince(0)`）すべての集約について、`rebuild` を行う。
- `catchUp` の説明から「作り直しにも使える」を除いた（壊れた Read Model は直さない）。
- Dispatcher とチェックポイントには触れない（作り直しは自分で追いつくので、チェックポイントを戻す必要はない）。

### モデルと定理
`DomainC.Runtime` に、作り直しをモデルの手の並びとして定義した。

```lean
def rebuild D P s i := execAll D P s [.loseReadModel, .readSnap i, .readStream i, .save i]
```

| 定理 | 内容 |
|---|---|
| `rebuild_recovers` | **どんな状態からでも**（保存された Read Model がどう壊れていても、各処理が何を持っていても）、作り直したあとの Read Model は、イベント列全体の Projection で、position は列の長さである。イベント列は変わらない |
| `rebuild_creachable` | 作り直しは、モデルの手だけでできている（Read Model の消失と、読む・読む・保存） |
| `rebuild_restores_inv` | ほかの処理が、壊れた Read Model から取ったスナップショットを持っていなければ、作り直しのあと、モデルの不変条件がすべて戻る（以後、Read Model は正当な接頭辞の Projection であり続ける） |
| `damaged_snapshot_survives_rebuild` | その条件は必要である。作り直しの前に壊れた Read Model を読んだ処理は、作り直しのあとでも、position が合えばその上に保存してしまう（反例） |

`sorry` はない。公理は `propext`・`Quot.sound` だけである（反例は公理なし）。`--arch clean` の manifest に、`runtime.model.rebuild_*`・`runtime.model.damaged_snapshot_survives_rebuild` として載る（Read Model を登録したとき）。

`scrub_recovers`（ADR-0054）との違い: あちらは「Read Model と、**すべての**処理のスナップショットを捨ててから追いつく」と仮定していた。`rebuild_recovers` は、ほかの処理のスナップショットについて何も仮定しない（直後の結果については、要らない）。仮定が要るのは、そのあとも壊れないこと（`rebuild_restores_inv`）のほうである。

### トレース
Read Model があるエントリのトレースの末尾に、7 手を加えた（1 本 26 手 → 33 手）。
1. `damageReadModel`: 保存された Read Model を壊す。4 通りを、トレースごとに使い分ける（position が列の終わりを指す／position はそのままでモデルが違う／position が 0 に戻りモデルは残る／position が列より先）。
2. 処理 1 が、壊れた Read Model を読み、イベント列を読み、追いつこうとする（直らないことが、期待値に出る）。
3. 処理 0 が `rebuild` する（期待値は、イベント列全体の Projection）。
4. 処理 1 が、持っていたスナップショットのまま、もう一度保存しようとする。
5. 処理 1 が `rebuild` する。

期待値は、これまでどおりモデルの関数（`Runtime.rebuild` など）を IR の評価器の上で動かして作る。作り直しのあとの値が Projection であることは、トレースの生成時にも確かめている。

### モデルの `save` と、生成した Projector の違い（今回見つかったもの）
モデルの `save` は、position が合えば、保留のイベントがなくても保存する（同じスナップショットを書き戻す）。生成した Projector は、保留がなければ保存しない。壊れていない状態では、両者は同じである（書き戻す値は、保存されている値に等しい）。**壊れたスナップショットを持つ処理では違いが出る**: モデルは壊れた値を書き戻し、生成したコードは何もしない。
- これは定理に反しない（生成したコードは、モデルの手を 1 つ行わないだけで、モデルは手を行わない実行も含む）。
- トレースの生成を、生成したコードに合わせた（`RuntimeGen.save`: 保留がなければ状態を変えない）。これまでのトレースの期待値は変わらない（先頭の 26 手は、変更の前後で一致する）。
- 反例の定理は、生成したコードでも起こる形にした（作り直しのあとに追記があり、壊れたスナップショットを持つ処理がその上に保存する）。

## 検証
- `lake build`、公理の監査（manifest の obligation として `proved`）。
- e2e `TestRuntimeConformance`（Subscription・Tricky・Meter。Read Model が 1・2・1 個。TypeScript と Python）:
  - 壊す手と作り直す手を含むトレース（各 24 本・792 手）が、すべての手のあとで一致する。
  - トレースの中に、「追いつきが残した値を、作り直しが変える」ものがあることを確かめる（壊れが実際に効いている）。
  - 生成した `rebuild` から `discard` を抜く変異が、トレースで検出される。
  - 検査の道具に、`readModelStore.<名前>.discard`（要件の検査）と `layers.rebuild`（2 つの集約を壊し、1 つの作り直しがもう 1 つに触れないこと、`rebuildAll`、`discard` のないストアを拒否すること）を加えた。`discard` が何も消さないアダプタは `readModelStore.*.discard` で失敗し、`discard` のないアダプタではトレースを再生せずに `failed` と報告する。
- e2e `TestSqliteAdapters`:
  - SQLite のストアの上で、壊す手と作り直す手を含むトレースが一致する。
  - **SQL で直接壊す**（`sqlite_processes rebuild`）: ゲートウェイを通さずに、ある集約の行の position を 5 進め、別の集約の行のデータを JSON でない文字列にする。追いつきは前者を「最新」と報告して直さない。後者は読めない。`rebuild` で前者が、`rebuildAll` で両方が、イベント列の Projection に戻る。イベント列は変わらず、別の接続からも作り直した値が見える。
  - SQLite の `discard` が何も消さない変異が、道具と、このテストの両方で検出される。

## 主張の範囲
- 定理はモデルについてのものである。生成した `rebuild` がモデルの `rebuild` と同じ結果になることは、トレースで**検査**している（証明ではない）。
- `rebuild_recovers` は「邪魔されなければ」の結果である（モデルの 4 手のあいだに、ほかの手が入らない）。作り直しの最中にほかの書き手が保存すると、生成したコードは条件つきの保存に失敗して読み直す（3 回まで）。それでも追いつけなければ `false` を返す。Read Model は、そのときも「捨てられた」か「ある接頭辞の Projection」のどちらかで、壊れた値には戻らない（壊れたスナップショットを持つ処理がいない限り）。
- **壊れたスナップショットを持つ処理を止めることは、利用者の仕事である**（`damaged_snapshot_survives_rebuild`）。生成したコードは、呼び出しをまたいでスナップショットを持たないので、該当するのは、壊れているあいだに読んで、まだ保存していない実行中の呼び出しだけである。それを防ぐ仕組み（世代番号を保存の条件に加えるなど）は入れていない。入れるには、`save` の形を変える必要がある。
- **壊れていることの検出**は、扱っていない。作り直すかどうかは、利用者が決める。
- 作り直しのあいだ、クエリは「Read Model なし」か、途中の値を見ることがある（`position` で分かる）。
- `rebuildAll` は、集約を 1 つずつ順に処理する。件数が多いときの時間や、途中で止まったときの再開は、扱っていない（もう一度呼べば、最初からやり直す。結果は同じになる）。

## 未決の事項
- ~~壊れたスナップショットの書き戻しを、仕組みで防ぐか（世代番号。`ReadModelStore.save` の形が変わるので、互換性のない変更になる）。~~ → ADR-0059 で決めた。Read Model に世代番号を持たせ、`save` が世代も確かめる。作り直しの前に読んだ処理の保存は拒否される。上の「壊れたスナップショットを持つ処理を止めることは、利用者の仕事である」と、定理 `damaged_snapshot_survives_rebuild`・`rebuild_restores_inv` の仮定は、ADR-0059 で置き換わった。
- 作り直しのあいだ、クエリに古い値を返し続ける方式（別の場所に作ってから切り替える）を用意するか。
- `rebuildAll` を、Dispatcher の操作としても用意するか（いまは `Projector` だけ）。

## 対象外（後回し）
- Read Model の定義を変えたときの移行（定義の版の管理）。作り直しそのものは、これで行える。
- 複数の集約をまたぐ Read Model。
