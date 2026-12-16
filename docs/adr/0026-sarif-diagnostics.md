# ADR-0026: IDE 連携としての SARIF 出力（P7 / D22）

- 状態: Accepted / 日付: 2026-12-17

## 決定
- `check`/`verify`/`explore` の `--format sarif` は、worker の診断を **SARIF 2.1.0** で出力する。VS Code の SARIF Viewer や GitHub の code scanning が、ソースの位置（ファイル・行・列。Lean の 0 始まりの列は SARIF の 1 始まりに変換）に表示できる。`--format json` は worker の応答をそのまま出力する（`--json` と同じ）。
- 診断コードは `ruleId`、義務 ID は `properties.obligationId`、severity は error/warning/note に対応させる。lowering の診断のようにモジュール名で位置を示すもの（`Tests.Fixtures.RecursiveOrder`）は、パス（`Tests/Fixtures/RecursiveOrder.lean`）に変換する。
- 変換は Go CLI の整形処理だけで、検証の判断はしない（ADR-0003）。
- Language Server（LSP）の実装は対象外。Lean のエディタ連携（lean4 の LSP）はそのまま使える。
