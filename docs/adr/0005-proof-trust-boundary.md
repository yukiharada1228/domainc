# ADR-0005: 証明の信頼境界と公理許可リスト

- 状態: Accepted / 日付: 2026-12-16

## 決定
1. 不変条件の義務（初期状態・保存）は `DomainC.Spec` の**型付き証明フィールド**とする。業務安全性の義務は**theorem 定数**としてレジストリに必須列挙し、worker が定数ごとに存在確認・公理監査を行い、**カーネルが検査した型を pretty-print して manifest に記録**する（自由記述の ID・説明文で義務を名乗れない。独立レビュー指摘 #1 による改訂）。
2. `sorry` は警告付きでエラボレートされるため、**警告の有無は検証の根拠にしない**。worker は実行時にコンパイル済み `.olean` を読み込み、`Lean.CollectAxioms` を**カーネル環境**に対して実行し、登録定数の推移的公理依存を監査する。
3. strict モードの許可リスト: `propext`, `Quot.sound`, `Classical.choice` のみ。`sorryAx`（sorry/admit）、`Lean.ofReduceBool`（native_decide）、ユーザー定義 axiom はすべて拒否。
4. 監査対象の定数が環境に存在しない場合も失敗とする（`CollectAxioms` は未知の定数を黙って無視するため）。
5. 監査失敗時は `proof_failed`（終了コード2）で、成果物を一切書かない。
6. 検証ステータスは `model` / `ir` / `backend` / `emission` を別々に記録する。P1 で `verified` になり得るのは `model` のみ。差分テストの成功を形式証明に昇格させない。

7. 生成物はコンパイル済みコードで計算されるため、Spec の依存閉包に core（Init/Std/Lean）外の `@[implemented_by]`・`@[extern]` があれば `E_COMPILED_OVERRIDE` で拒否する（指摘 #2）。

## 既知の限界（残課題）
- 不変条件の 2 義務は同じ定数 `…spec` を監査するため、どちらかに `sorry` があると両方 `rejected` と報告される。
- 安全性 theorem が言及する `step` と `machine.step` が同一であることは `machine` の定義（`step := step`）による。機械的な照合は P3 の Rule DSL で行う。
- core ライブラリ内の `extern`/`implemented_by` は信頼する。
- P1 の遷移関係 `Transition` は `step` から定義されるため、soundness/completeness は定義上自明（`Iff.rfl`）。規則 DSL から関係と関数を独立に導出し非自明にするのは P3。
- （解消済み、ADR-0016）監査と生成は同じ `.olean` 環境を使う。状態機械はカーネル簡約で抽出し、IR はカーネル定義から lowering する。ビルド成果物の改ざんは対象外。

## 検証
`compiler/Tests/AuditMain.lean`（`audit-selftest`）と、テスト専用 worker `domainc-worker-test`（負例 `Test.SorryOrder` / `Test.MissingProof` / `Test.OverrideOrder` を登録。本番 worker には含めない）を使う E2E が sorry・native_decide・独自 axiom・未存在定数の拒否と、正当な証明の受理を検査する。

## P3 独立レビューを受けた改訂（2026-12-16）
- Spec のフィールド（`initialInv`/`preserves`）は**フィールドごとに**監査する（`auditExpr`）。不変条件がカーネル簡約で `fun _ => True` になる場合、2 つの不変条件の義務は内容が自明なので **proved として数えない**。代わりに情報診断 `I_TRIVIAL_INVARIANT` を出す。
- 汎用定理は `generic.*`（全機械について 1 度だけ証明したライブラリ定理）として表示する。P1 の自明な `step ↔ Transition` は義務から外した。
- 安全性定理の命題が、エントリのモジュールで定義された定数に一切言及しない場合（例: `True`）は `E_UNRELATED_STATEMENT` で拒否する。これは最低限の構文的な検査であり、命題が「意図どおり」かは人間のレビュー（manifest の `statement`）に依存する。
- `check`/`generate` は監査対象のビルドが古くないかを検査する。Lake の `.trace` に記録されたソースハッシュと現在の内容を比べ、不一致なら `E_STALE_BUILD`（終了コード 1）。比較するのはモジュール自身のソースだけ。
