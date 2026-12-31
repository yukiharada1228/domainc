# 検証ステータスと証明済み範囲（P1 時点）

| 段階 | 値 | 意味 |
|---|---|---|
| `model` | `verified` | 登録 Spec の必須義務がカーネルで検査され、公理監査（ADR-0005）を通過した |
| `ir` | `not_verified`（既定）/ `verified`（`--backend verified` で、全定義の翻訳検証 `tv_i` と合成 `e2e_i` がカーネルで通った場合） | ADR-0024。定義ごとの検証で、lowering の一般的な証明ではない |
| `backend` | `not_verified`（既定）/ `verified`（`--backend verified`、IR のみ） | 検証済みバックエンドは `DomainC.Verified.compile_correct` で IR→JExpr の意味保存を証明済み（ADR-0023） |
| `emission` | `not_verified` | JExpr→TS テキストの印字器と、実際の JS エンジンとの対応は未証明（P6 #27） |

> 注: Order と Expense の不変条件は `True` で自明なため、`model.initial_invariant`/`model.preserves_invariant` は義務に数えず、情報診断 `I_TRIVIAL_INVARIANT` を出す（P3 独立レビュー）。`generic.*` は全機械について証明したライブラリ定理。

## Order で証明済みの命題（Lean kernel、許可公理 `propext` のみ）
| 義務 ID | 内容 | 定数 |
|---|---|---|
| safety.Domain.Order.shipped_cannot_cancel | `step shipped cancel = error invalidTransition` | `Domain.Order.shipped_cannot_cancel` |
| safety.Domain.Order.cancelled_is_terminal | `∀ c, step cancelled c = error invalidTransition` | `Domain.Order.cancelled_is_terminal` |
| safety.Domain.Order.approved_can_cancel | `step approved cancel = ok cancelled`（ADR-0009） | `Domain.Order.approved_can_cancel` |
| safety.Domain.Order.success_count | 20 組中ちょうど 6 組が成功 | `Domain.Order.success_count` |
| safety.Domain.Order.table_size | 導出表は 20 行 | `Domain.Order.table_size` |
| generic.determinism | 成功遷移の決定性 | `DomainC.Machine.transition_deterministic` |
| generic.table_sound | 表の各行は `step` と一致 | `DomainC.Machine.table_sound` |
| generic.table_complete | 全 (s, c) が表に含まれる | `DomainC.Machine.table_complete` |

加えて `FiniteEnum` インスタンスが完全性・重複なし・識別子の重複なしを証明している。

## 証明されて**いない**こと
- 生成 TypeScript が遷移表と同じ意味を持つこと（`emit` の正しさ）。差分テスト（20 組を実 JS で評価し Lean の評価と比較）で補助的に確認しているが、形式証明ではない。
- Mermaid 図が遷移表と一致すること（golden テストのみ）。
- （解消、ADR-0016）生成される遷移表は、カーネル簡約で抽出したものでコンパイル済みコードを使わない。

manifest の各義務の `statement` は worker がカーネル上の型を pretty-print したもので、自由記述ではない。

## Account（P2、`Domain.Account`）で証明済みの命題（Lean kernel、公理監査済み）
| 義務 ID | 内容 |
|---|---|
| safety.Domain.Account.withdraw_conserves | `withdraw amt a = ok a'` → `a'.balance + amt = a.balance` かつ凍結フラグ不変 |
| safety.Domain.Account.withdraw_insufficient | 凍結なし・残高 < 金額 → `error insufficientFunds` |
| safety.Domain.Account.withdraw_exact | 全額出金で残高 0 |
| safety.Domain.Account.frozen_blocks_withdraw / frozen_blocks_deposit | 凍結中は `error frozen` |
| safety.Domain.Account.deposit_then_withdraw | 入金のあと同額を出金すると元の口座に戻る |
| safety.Domain.Account.netChange_spec | `netChange d w + w = d`（Int） |

`deposit`・`withdraw`・`netChange` は IR に lowering され（ADR-0013）、TypeScript を生成する（ADR-0014）。**lowering とバックエンドの意味保存は未証明**で、ir/backend/emission は not_verified のまま。Lean の IR 評価と生成 JS の一致は、境界ケース 15 件の差分テストで補助的に確認している。

## Expense（P3、Rule DSL、`Domain.Expense`）で証明済みの命題
| 義務 ID | 内容 |
|---|---|
| safety.Domain.Expense.rules_exclusive | どの (状態, コマンド) にも、適用できる規則は高々 1 つ |
| safety.Domain.Expense.step_iff_rules | `step s c = ok t ↔ Rel s c t`（規則から定義した関係との同値。汎用定理 `RuleSystem.step_iff_rel` の具体化） |
| safety.Domain.Expense.only_finance_pays | finance 以外の支払いは `unauthorized` |
| safety.Domain.Expense.finance_pays | finance の支払いは `paid` と `[paid]` イベント |
| safety.Domain.Expense.two_approvals_needed | 提出直後の承認 1 回では approved にならない |
| safety.Domain.Expense.paid_is_terminal | paid からはすべて `invalidTransition` |
| safety.Domain.Expense.send_back_then_resubmit | director の差戻し→再提出で submitted |
| safety.Domain.Expense.table_size | 表は 84 行 |
| safety.Domain.Expense.decide_iff_rules | `decide s c = ok (t, evs) ↔ RelE s c t evs`（イベントを含む） |
| safety.Domain.Expense.machine_step_eq | 生成機械の step = 規則系の step |

generic の義務（table_sound/complete、決定性）も同じく証明済み。生成 TS・Mermaid の意味保存は未証明（差分テスト 84 行とイベントで補助的に確認）。

## Order の Decider 形（ES Epic、`Domain.OrderES`）
義務: `generic.decider.*`（全 Decider についての定理 6 件）と、safety.Domain.Order.{decider_exclusive, decider_step_eq, step_is_fold, esMachine_step_eq, decider_shipped_cannot_cancel, decider_cancelled_terminal, replay_example}。不正な（`Valid` でない）イベント履歴の replay は安全とは主張しない（ADR-0018）。

## Ledger（D20、リスト）
安全性: `total_append`（合計は連結に対して加法的）、`count_spec`、`applyAll_le`（順次出金後の残高は元の残高以下）、`net_spec`。`--backend verified` では lowering の翻訳検証（`tv_i`/`e2e_i`）と `compile_correct` により、`model`/`ir`/`backend` が verified（`emission` は not_verified）。

## Python の出力と、クリーンアーキテクチャの構成（ADR-0046、ADR-0047）
- `--target python` の出力は証明の対象外（`backend` / `emission` は not_verified）。testgen の fixture（Lean の参照意味論の期待値）と、全 IR 構文のカバレッジで照合している。型については、e2e が生成する 8 つのエントリと全 IR 構文のモジュールが `mypy --strict`（Python 3.9 と、実行している版）を通ることを、e2e（`TestPythonModulesStrictTypes`）で確かめている。
- `--arch clean` が生成する外側の層（ユースケース・ポート・コントローラ・プレゼンタ・Composition Root）は配線だけで、業務の規則を持たない。証明の対象外（not_verified）で、manifest の `verification` はドメイン層の生成についての値のまま。保証されるのは、従来どおり `model`（と `--backend verified` のときの `ir` / `backend`）だけである。
- 構成については、同じシナリオを TypeScript（両 backend）と Python のコントローラ経由で実行して ViewModel の一致を確かめ、import が依存の向き（domain ← application ← adapters ← main）を守ることを検査している。形式証明ではない。
- 型については、生成した TypeScript が strict の `tsc` を通ること、生成した Python が `mypy --strict`（Python 3.9 と、実行している版の 2 通り）を通ることを、e2e で確かめている。Python の層は、e2e が生成する 5 つのドメイン（Subscription、Approval、Tricky、Toggle、Meter）すべてで確かめる。CI は `tests/mypy-requirements.txt` の版の mypy を使う。手元に mypy がなければ、`scripts/check.sh` はこの検査を飛ばし、飛ばしたことを表示する。

## Query 側（Read Model とクエリ。ADR-0048）
- Subscription の Read Model `billing` について証明済み（Lean kernel、公理監査済み）:
  - `safety.Domain.Subscription.billing_matches_state`: どの履歴でも、Read Model の課金・返金の合計は、書き込みモデル（`replay`）のものと一致する。
  - `safety.Domain.Subscription.billing_refunded_le_charged`: 正当な履歴では、Read Model の返金の合計は課金の合計を超えない。
- 証明されて**いない**こと: Read Model がどこまで追いついているか（遅れ）、イベントの配信の順序・重複・結果整合性。生成する Query 側の層（クエリの Interactor、Projector、ストア）は配線だけで、not_verified。
- 登録した初期値・ステップ・クエリの型は、生成の前に IR 上で検査する（合わなければ `E_ARCH`）。

## 実行規則のモデル（ADR-0049）
- `DomainC.Runtime`（`compiler/DomainC/Model/Runtime.lean`）で、`--arch clean` が生成する手順を遷移系としてモデル化し、任意の Decider と Projection について証明済み（Lean kernel、公理は `propext`・`Quot.sound`）: 到達可能なすべての状態で、イベント列は正当な履歴、Read Model はその正当な接頭辞の Projection、position は後退しない、邪魔されずに追いつけば最新になる。`--arch clean` の manifest に `runtime.model.*` として載る。
- Subscription への具体化: `safety.Domain.Subscription.runtime_money_safe`、`safety.Domain.Subscription.runtime_billing_refunded_le_charged`。
- 証明されて**いない**こと: 生成された TypeScript / Python がこのモデルどおりに動くこと（not_verified。シナリオのテストだけ）。モデルの前提（各手が不可分、版 = イベントの件数、耐久性）をアダプタが満たすこと。クラッシュ、複数の集約、配信の順序と重複、活性。

## モデルと生成した層の対応（ADR-0050）
- 証明済み: `DomainC.Runtime.exec`（モデルの 1 手を行う関数）は、`Step` の 1 手であるか何も変えない（`exec_sound`）。`exec` を重ねて得られる状態はすべて到達可能で、不変条件を満たす（`execAll_reachable`）。
- **検査**（証明ではない）: `testgen --runtime` が `exec` を IR の評価器の上で実行して作ったトレースを、生成した TypeScript / Python の層で実行し、すべての手のあとのストアの中身が一致することを e2e で確かめている。変異（無条件の追記・保存、追いつきでの取りこぼし）が検出されることも確かめている。トレースは標本で、生成した層は引き続き not_verified。

## 故障を入れたモデル（ADR-0051）
- 証明済み（Lean kernel）: プロセスのクラッシュ（写しを失って再開）と Read Model の消失が、いつ・何回起きても、不変条件は保たれる（`freachable_inv`、`freachable_safe`、`freachable_read_model`）。故障は保存されたイベントを変えない（`Fault.stream_eq`）。どの状態からでも、1 回邪魔されずに追いつけば、Read Model はイベント列全体の Projection になる（`recover`）。
- Subscription への具体化: `runtime_money_safe`・`runtime_billing_refunded_le_charged`（故障を含む形に強めた）、`runtime_billing_recovers`。
- 証明されて**いない**こと: 1 手の途中での停止、イベントストアの消失、コマンドの再送による二重適用、活性。生成した層については、故障を含むトレースでの検査だけ（ADR-0050）。

## コマンド ID（ADR-0052）
- 証明済み（Lean kernel）: コマンド ID を追記と同じ不可分な書き込みで記録する系では、到達可能なすべての状態で、記録された ID に重複がない（`applied_at_most_once`）。イベント列は記録された追記の並びに等しい（`stream_is_log`）。ID ごとの記録は変わらない（`IStep.result_stable`）。ID がなければ送り直しで二重に適用されること（`resent_command_applies_twice`）と、ID があれば 1 回であること（`resent_command_with_id_applies_once`）も、カウンタの例で示している。
- 証明されて**いない**こと: 生成した層と自分で書いたアダプタが、ID の記録を追記と原子的に行うこと（生成したメモリ上のストアについては、送り直しを含むトレースで検査している）。最初の試行と同じ答えが返ること（保証するのは、効果が高々 1 回であること）。

## 複数の Read Model と配信（ADR-0053）
- 証明済み（Lean kernel）: Read Model が複数あり、通知が任意の順序・回数で届く（または届かない）系で、どの Read Model も常にイベント列の正当な接頭辞の Projection である（`mreachable_read_model`）。Read Model どうしは矛盾しない（`read_models_consistent`）。版の合った通知の適用は、イベントをそのまま適用したものに等しい（`receive_is_apply`）。どの Read Model も、1 回追いつけば最新になる（`mcatch_up`）。
- 証明されて**いない**こと: 2 つの Read Model が同じ時点を見ていること、複数の集約をまたぐ Read Model、配信の層の実装、活性。生成した層については、通知の配達を含むトレースでの検査だけ。

## 書き込みが「全部か無か」でないとき（ADR-0054）
- 証明済み（Lean kernel）: 1 回の追記が一部だけ書かれると、イベント列が正当な履歴でなくなり、`step` が保つ不変条件が破れる（`torn_append_breaks_invariants`。反例）。Read Model のストアがどう壊れても、保存されたイベント列は不変条件を満たす（`creachable_safe`）。壊れた Read Model は追いつきでは直らない（`corrupt_position_defeats_catch_up`。反例）が、Read Model とスナップショットを捨てて追いつけば直る（`scrub_recovers`）。
- 証明されて**いない**こと: 自分で書いたアダプタが、追記を全部か無かで行うこと。壊れたことの検出。イベントストアの消失からの復旧（できない）。

## Dispatcher（ADR-0055）
- 証明済み（Lean kernel）: あるプロセスが Read Model を順に追いつかせると、邪魔されなければ、そのすべてがイベント列全体の Projection になる（`dispatch_all`）。Dispatcher の 1 巡はモデルでは追いつきの並びなので、これまでの不変条件と復旧の性質がそのまま成り立つ。
- **検査**（証明ではない）: チェックポイントの規則（追いつかせられなかった集約を越えて進めない）、複数の集約にまたがる動作、`deferred` での動作を、TypeScript と Python で e2e で確かめている。
- 証明も検査もして**いない**こと: 巡回が呼ばれ続けること（活性）、`changesSince` の通し番号の順序についての要求をアダプタが満たすこと。

## アダプタの検査の道具（ADR-0056）
- **検査**（証明ではない）: `--arch clean` の生成物に含まれる道具（`conformance/adapter_conformance`）が、利用者のストアの上でトレースを再生し、アダプタへの要件を 1 つずつ検査する。生成したメモリ上のストアは、TypeScript・Python とも全トレースと全検査に合格する。要件を 1 つずつ破ったアダプタ（23 組）が、その要件の検査で失敗することを e2e で確かめている。
- 道具が検査**できない**こと: 書き込みの途中で処理が止まったときの「全部か無か」、壊れた Read Model の検出、`changesSince` の通し番号と確定の順の食い違い、電源断に対する耐久性。合格は、アダプタが要件を満たすことの保証ではない。

## SQLite のアダプタ（ADR-0057）
- **検査**（証明ではない）: 生成した SQLite のストアが、検査の道具の全トレースと、外から行える全検査に合格する（TypeScript・Python、別の接続からの同時の書き込みと耐久性を含む）。4 プロセスからの同時の書き込みで、イベント列が受理されたコマンドの列に一致する。プロセスをすべての SQL 文の直前で強制終了しても、データベースはモデルの到達できる状態にあり、同じコマンド ID で送り直して続ければ、止めなかった実行と同じ結果になる。版の確認・position の確認・世代の確認・コマンド ID の記録・トランザクションを外す変異が検出される。 TypeScript の層が書いたデータベースファイルを Python の層が開いて続き（コマンド、同じコマンド ID での送り直し、クエリ、作り直し）を行っても、その逆でも、出力と保存された行の値が、片方の言語だけで実行したときと一致する（`TestTwoLanguagesOneSqliteFile`。4 ドメイン。2 つの言語を**同時に**動かす場合は検査していない）。
- 検査して**いない**こと: 電源断・OS のクラッシュ、ネットワーク上のファイルシステム、仕様を変えたあとの保存済みのイベント。SQLite そのものは信頼している。

## Read Model の作り直し（ADR-0058）
- 証明済み（Lean kernel、公理は `propext`・`Quot.sound`）: どんな状態からでも、作り直し（Read Model を捨てて、読む・読む・保存）のあとの Read Model は、イベント列全体の Projection である（`rebuild_recovers`）。ほかの処理が何を持っていても、作り直しのあとは不変条件が成り立つ（`rebuild_restores_inv`。世代による。次の節）。
- **検査**（証明ではない）: 生成した `Projector.rebuild` が、モデルの `rebuild` と同じ結果になること（壊す手と作り直す手を含むトレース。TypeScript・Python、メモリ上のストアと SQLite）。SQLite の行を SQL で直接壊しても（position の改変、読めないデータ）、作り直しで Projection に戻ること。
- 証明も検査もして**いない**こと: 壊れていることの検出、作り直しの最中にほかの書き手が動く場合の活性（安全性は次の節で証明している）、件数が多いときの `rebuildAll`。

## Read Model の世代番号（ADR-0059）
- 証明済み（Lean kernel、公理は `propext`・`Quot.sound`。反例は公理なし）: 作り直しのあと、ほかのどの処理の保存も、読み直すまで拒否される（`stale_save_refused`）。壊れた Read Model を捨てたあとは、どの処理のどの手が、どの順でいくつ起きても（作り直しの残りの手のあいだに挟まっても、クラッシュや再度の消失があっても）、Read Model は正当な接頭辞の Projection である（`discard_then_any_steps`、`FStep.liveInv`、`LiveInv.read_model`）。そこから邪魔のない追いつき 1 回で、イベント列全体の Projection になる（`LiveInv.catch_up`）。作り直しのあと、古い世代のスナップショットを忘れた系で `Inv` が成り立つ（`rebuild_restores_inv`。ほかの処理についての仮定なし）。世代を進めなければ、壊れたスナップショットの保存が受理される（`same_generation_admits_damaged_snapshot`。反例）。これまでの定理は、世代を入れたモデルでも同じ文で成り立つ。
- 証明の**範囲外**: 系そのものについての `Inv`（古い世代のスナップショットは、壊れたまま処理の手元に残りうる。保存できないだけである）。世代そのものが壊れる・戻る場合（行を直接消す、空の保存先に取り替える）。作り直しが、ほかの書き手に邪魔され続けても終わること（活性）。
- **検査**（証明ではない）: 生成した層（ポート、メモリ上のストア、SQLite のストア、Projector、道具）が、世代を入れたモデルのトレースと一致すること（TypeScript・Python。「作り直しの前に読んだ処理が、position の合う保存を拒否される」手順を含む）。世代を無視するストア、世代を進めない `discard` が、道具の `readModelStore.<名前>.generation`・トレース・`layers.rebuild` で検出されること。SQLite で、別のプロセスが壊れた Read Model を読んだあとに作り直しても、そのプロセスの保存が拒否され、Read Model が正しいままであること。`discard` の途中でプロセスを止めても、「取り除かれたが世代はそのまま」にならないこと。世代のない以前の版のデータベースファイルを開いて、そのまま使えること。
- 検査して**いない**こと: `load` が世代とスナップショットを同じ時点で読むこと（SQLite のストアは 1 つの文で読むが、競合を起こすテストはない）。以前の版の層と、いまの版の層を同時に動かした場合。

## Saga（ADR-0067）
- 証明済み（Lean kernel。例 `Domain.Fulfillment`）: 断念したら、受理された引当をすべて戻す。断念したあとに届いた引当も戻す（`compensates`）。行き止まりがない（`terminates`）。引当のあと、ほかの処理がその注文を戻さず出荷しない限り、戻すコマンドは受理される（`release_accepted`）。遅れて届いた引当を無視する Saga は補償の義務を満たさない（`naive_misses_late_reservation`。反例）。
- 証明済み（Lean kernel。例 `Domain.Checkout`）: 在庫の引当と決済の仮押さえを同時に出し、断念したら受理された方をすべて取り消す。断念したあとに届いた受理も（`compensates`）。行き止まりがない（`terminates`）。仮押さえのあと、ほかの処理がその注文の仮押さえを取り消さず確定しない限り、取り消しは受理される（`cancelHold_accepted`）。段階 5（期限、タイマーという参加する集約）: 完了したあとに届いた期限切れは構成を変えない（`timedOut_after_completed`）。期限切れが断念させるのは決着していない状態だけ（`timedOut_gives_up_only_unsettled`）。決着したら期限の取り消しを出している（`timer_cancelled`）。予約した期限は高々 1 回しか発火せず、取り消しが受理されたら発火せず、期限の前には発火しない（`deadline_fires_once`・`deadline_cancelled_no_fire`・`deadline_not_early`。Timer の `decide` と `evolve` から）。
- 証明済み（Lean kernel。駆動のモデル `DomainC.Runtime`、すべての Saga と参加する集約について）: 駆動するプロセスがどう並行し、クラッシュし、送り直しても、参加する集約のイベント列は正当な履歴である（`saga_participant_safe`）。Saga のコマンドは高々 1 回だけ適用または拒否される（`saga_command_once`）。参加する集約が受けた Saga のコマンドは、Saga の `react` が出したものだけ（`saga_commands_from_spec`）。入力は高々 1 回だけ Saga を進める（`saga_input_once`）。保存された入力は段階 1 の到達可能な構成になり、段階 1 の義務が保存された Saga に成り立つ（`saga_log_reachable`、`saga_compensates_stored`）。記録された結果は、参加する集約の記録と一致し続ける（`saga_replies_truthful`）。邪魔されなければ、出したコマンドの結果をすべて記録できる（`saga_catch_up`）。拒否は記録しないと安定しない（`refusal_not_stable`。反例）。
- **検査**（証明ではない）: 生成した Saga を駆動する層（TypeScript・Python、メモリ上と SQLite のストア）が、同じシナリオで同じ結果を返すこと。シナリオには、参加する集約のイベントの配達と読み直しを含む（`TestSagaRunner`）。参加する集約の生成した層が、拒否と Saga の ID を記録すること（`eventStore.refusals`、`eventStore.sagaIds`、`TestCleanArchitecture`、`TestSqliteAdapters`）。生成した Saga を駆動する層が、駆動のモデルを実行したトレース（`sexec`。`sexec_sound` でモデルの 1 手か何もしないことを証明済み）の各手のあとに、モデルと同じ Saga のストアを持つこと。駆動を書き換える 3 種の変異を検出する（`TestSagaRunner`）。プロジェクト側の `[[saga]]` でも同じ（`TestProjectSaga`）。段階 4: トレースを SQLite の Saga のストアとチェックポイントの上でも再生する（プロセスごとに別の接続で同じファイル）。トレースに参加する集約の追記と `deliver`（チェックポイントの喪失、追記の途中のクラッシュ、もう一方のプロセスの並行の配達）を含め、同じイベントが 2 回記録されないことを照合する。結果の未着のコマンドが同時に 2 つある例 `Domain.Checkout`（在庫の引当と決済の仮押さえ）で、送る順序を変える変異、`deliver` のイベントの番号の誤り、チェックポイントを進めない SQLite のストアを検出する（`TestSagaTwoInFlight`）。段階 5: トレースに 2 つの feed（参加する集約とタイマー。別々のチェックポイント）と、返信と期限切れの競合を含める。2 つの feed が 1 つのチェックポイントを共有する `deliver` と、決着したあとに期限の取り消しを出さない Saga のコードを検出する（`TestSagaTwoInFlight`）。段階 6: トレースの追記を、参加する集約の生成したイベントストア（メモリ上・SQLite）に行い、`deliver` にその `sagaChangesSince` を読ませる。チェックポイントと同じ sequence の追記も返す `sagaChangesSince`、別の Saga の ID を記録する相関つきの追記、sequence の順に返さない SQLite のイベントストアを検出する（`TestSagaTwoInFlight`）。段階 7（乱数による検査で、証明でも網羅でもない）: 複数の OS プロセスが同じ SQLite のファイルに同時に書き込み、途中で強制終了しても、入力の二重記録・コマンドの二重適用・参加する集約の記録との食い違い・到達できないログ・feed のイベントの取りこぼしや二重記録が起きず、補償と期限の取り消しが出ていること。版を確かめずに記録する Saga のストアと、コマンド ID の重複を確かめない参加する集約のイベントストアを検出する（`TestSagaConcurrentSqlite`）。
- 証明されて**いない**こと: 生成した Saga を駆動する層がモデルどおりに動くこと（not_verified。モデルを実行したトレースとの照合は検査で、証明ではない）。活性。複数の Saga のインスタンス、参加する集約のイベントが Saga に届くこと（事実の入力は、結果でない限り、いつ・どんな値でも記録できるとしている。配達 `deliver` の `translate` は利用者のコードで、検証しない。トレースは生成したイベントストアを道具のイベントの型で使い、参加する集約の実際のイベントの型は対象外）、時間（期限は段階 5 でタイマーという参加する集約として扱う。タイマーを動かすもの（`fire` を出す cron など）と時計の正しさは対象外で、期限切れが実際に届くことは主張しない）。SQLite 以外のデータベースでの同時書き込み、ネットワーク越しのファイルシステム、電源断（SQLite の同時書き込みは段階 7 のストレステストで検査するだけ）。参加する集約の「読む・判定する・追記する」は 1 手として扱っている（ADR-0049 の `append_decided_on_stream` が根拠）。

## Saga の進行役（ADR-0066、`examples/order-saga`）
- 証明済み（Lean kernel。プロジェクト側のドメインの `safety`）: 正当な履歴で、送った依頼は現在の段階の計画にちょうど等しい（`sent_is_plan`）。同じ依頼を 2 回送らない（`requests_unique`）。補償で戻す数量は確保した数量に等しい（`release_matches_reservation`）。在庫を戻すのは決済が断られ在庫が確保されていたときだけ（`release_only_after_decline`）。出荷は決済の成功のあとだけ（`ship_only_after_payment`）。決済は確保のあとだけ（`charge_only_after_reservation`）。出荷と補償の両方は起きない（`ship_or_release`）。終わった Saga に中途半端な手順が残らない（`finished_settled`）。すべての状態で、受理した返事が再び届いてもイベントを出さない（`redelivery_emits_nothing`）、終わった Saga は何も出さない（`finished_frozen`）、終わっていない段階には進める返事がある（`progress`）。
- 証明の**範囲外**: 依頼と返事の配信（届くこと、届くまでの時間）、参加サービスの正しさ、時間切れ、活性（返事が届けば終わること）、中継・チェックポイント。
- **検査**（証明ではない）: e2e `TestOrderSagaApp`。例のアプリ（進行役・イベントストアを読む中継・同じ依頼 ID に同じ返事を返す参加サービスの模擬）で、正常な流れ・補償・確保の拒否・返事の重複・中継がチェックポイントの保存前に止まった場合を確かめる。ランダムな返事（重複・順序の入れ替わり）で、証明した性質が生成コードで成り立ち、両 backend が一致する。Go・Rust の出力がコンパイルできる。
