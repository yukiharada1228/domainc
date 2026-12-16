# ADR-0017: Rule DSL とイベント（D11）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `DomainC.RuleSystem` は規則のリストを正本とする。規則は安定 ID、入力状態、コマンド種別（`kindOf`）、コマンドに対する guard、結果（`allow 遷移先 イベント列` / `deny エラー`）を持つ。
- **暗黙の優先順位は持たない**: ある (状態, コマンド) に適用できる規則がちょうど 1 つならその結果、0 個なら `noRule` エラー。2 個以上は**排他性の義務 `Exclusive`** で排除する。`exclusiveB`（全列挙）と `exclusive_of_B` により `by decide` で証明でき、重複があると証明できないため登録・生成されない（E2E: AmbiguousRules）。
- 規則から次のものを**同時に導出する**: decider（`decide : S → C → Except E (S × List Ev)`）、`step`、イベント関数、遷移関係 `Rel`（規則から独立に定義）。`step_iff_rel`（排他的なら `step s c = ok t ↔ Rel s c t`）は全規則系について 1 回だけ証明した汎用定理で、P1 の自明な同値（`Iff.rfl`）と違い、非自明である。
- 状態機械（`Machine`）にイベントの識別子を持たせ（既定は空）、`MachineData` に `events`/`rowEvents` を追加した。TS は `ExpenseEvent` 型と `events(state, command)` を出力し、Mermaid は辺のラベルにイベントを付ける。イベントのない Order の出力は変わらない（golden で確認）。
- 認可は明示的な入力: コマンドが行為者の役割を持つ（計画書 §5.2）。
- 識別子は**文字列リテラル**で書く。カーネル簡約で抽出するため、`++` などで計算した文字列は受け付けない（`E_EXTRACT` で明示的に拒否）。

## 例: Expense
2段階承認（manager→director）、どちらの承認者からも差戻し、再提出、経理（finance）による支払い。12 規則・84 行。カーネルで検査した義務: 排他性、`step_iff_rules`、経理以外は支払えない、経理なら支払える（イベント込み）、1 回の承認では approved にならない、paid は終端、差戻し→再提出、表は 84 行。

## 残課題
- guard は有限のコマンドに対する Bool 関数。データを持つ guard・更新は IR 側（E06 #42）で扱う。
- 「仕様を 1 か所変えると全生成物に反映される」ことは構成によって保証する（すべて同じ規則リストから導出）。変更を加えたうえでの E2E は未実施。
