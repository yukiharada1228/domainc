# ADR-0009: Order 仕様の矛盾解消（approved → cancel を追加）

- 状態: Accepted（2026-12-17 所有者確認済み）/ 日付: 2026-12-16

## 文脈
計画書 §5 の `step` は成功遷移が **5 件**（draft→submit, submitted→approve, approved→ship, draft→cancel, submitted→cancel）しかない。一方 §13・§14 の受入基準は「20 組のうち **6 成功・14 失敗**」。両立しない。実際に `machine.successCount = 6` を `decide` で証明しようとすると、Lean が命題が偽であることを示して失敗した（負例 `tests/negative/wrong_success_count.lean` に記録）。

## 選択肢
1. §5 のコードを正とし受入基準を 5/15 に変える — 受入基準の緩和にあたるため不採用。
2. **`approved → cancel ⇒ cancelled` を追加して 6/14 にする（採用）。** §5 が特に「出荷済みからキャンセル不可」を安全性として挙げていることから、出荷前の承認済み注文はキャンセル可能という意図と解釈した。
3. 別の遷移を追加 — 根拠が弱い。

## 決定
選択肢 2。`examples/order/Order.lean` に該当行と理由のコメントを追加し、`approved_can_cancel` を証明した。

## 帰結
所有者が別の意図（例: 5/15 が正）を示した場合は、本 ADR を Superseded にし、受入基準側の修正として明示的に扱う。
