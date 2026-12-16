# 検証ステータスと証明済み範囲（P1 時点）

| 段階 | 値 | 意味 |
|---|---|---|
| `model` | `verified` | 登録 Spec の必須義務がカーネルで検査され、公理監査（ADR-0005）を通過した |
| `ir` | `not_verified` | IR は未導入（P2） |
| `backend` | `not_verified` | TS エミッタの意味保存は未証明（P6） |
| `emission` | `not_verified` | 出力テキストとの対応は未証明（P6） |

## Order で証明済みの命題（Lean kernel、許可公理 `propext` のみ）
| 義務 ID | 内容 | 定数 |
|---|---|---|
| model.initial_invariant | `Inv initial`（Order では `Inv := True`） | `Domain.Order.spec` |
| model.preserves_invariant | `Inv s → step s c = ok s' → Inv s'` | `Domain.Order.spec` |
| safety.Domain.Order.shipped_cannot_cancel | `step shipped cancel = error invalidTransition` | `Domain.Order.shipped_cannot_cancel` |
| safety.Domain.Order.cancelled_is_terminal | `∀ c, step cancelled c = error invalidTransition` | `Domain.Order.cancelled_is_terminal` |
| safety.Domain.Order.approved_can_cancel | `step approved cancel = ok cancelled`（ADR-0009） | `Domain.Order.approved_can_cancel` |
| safety.Domain.Order.success_count | 20 組中ちょうど 6 組が成功 | `Domain.Order.success_count` |
| safety.Domain.Order.table_size | 導出表は 20 行 | `Domain.Order.table_size` |
| model.step_relation_sound_complete | `step s c = ok s' ↔ Transition s c s'`（P1 では定義上自明） | `DomainC.Machine.step_iff_transition` |
| model.determinism | 成功遷移の決定性 | `DomainC.Machine.transition_deterministic` |
| model.table_sound | 表の各行は `step` と一致 | `DomainC.Machine.table_sound` |
| model.table_complete | 全 (s, c) が表に含まれる | `DomainC.Machine.table_complete` |

加えて `FiniteEnum` インスタンスが完全性・重複なし・識別子の重複なしを証明している。

## 証明されて**いない**こと
- 生成 TypeScript が遷移表と同じ意味を持つこと（`emit` の正しさ）。差分テスト（20 組を実 JS で評価し Lean の評価と比較）で補助的に確認しているが、形式証明ではない。
- Mermaid 図が遷移表と一致すること（golden テストのみ）。
- worker のコンパイル済みコードがカーネル定義と同じ値を計算すること（信頼仮定）。
- 監査した `.olean` と生成に使った worker 内の値が同一ビルド由来であること（ハッシュ未照合）。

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
