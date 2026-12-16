# ADR-0015: 証明ゲートとソース検証 `verify`（D10）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- 証明義務はエントリごとに列挙する（`obligationChecks`）。状態機械があれば `model.initial_invariant`・`model.preserves_invariant`・汎用定理 4 件、加えて登録した安全性定理（`safety.<宣言名>`）。義務が 1 件もないエントリは `E_NO_OBLIGATIONS` で verified にしない。
- `domainc check` / `generate` はコンパイル済みの `.olean` を公理監査する（ADR-0005）。生成は監査を通った場合だけ行い、失敗時は既存の成果物を保持する（ADR-0008）。
- `domainc verify --entry X` は、エントリのソースファイルを Lean のフロントエンド（`Parser.parseHeader`・`processHeader`・`IO.processCommands`）でエラボレートし直す。
  - エラーの位置を義務の宣言範囲に対応付け、`E_PROOF_FAILED [義務 ID]` として**未解決ゴールを含むエラーテキスト**を報告する（計画書 §7.1）。
  - Lean は失敗した証明に `sorry` を挿入するため、得られた環境で公理監査を行うと `sorryAx` が検出される。失敗は 2 重に報告され、隠れない。
  - 義務の範囲外のエラーは `E_ELAB`（入力エラー、終了コード 1）。義務の失敗・監査の失敗は終了コード 2。
  - 診断のパスは、コンパイラディレクトリからの相対パス（絶対パスは出さない）。
- 公理の許可リストは ADR-0005 で固定（`propext`・`Quot.sound`・`Classical.choice`）。

## 限界
- `verify` はソースのマクロとエラボレータを実行する。未信頼のソースは対象外（docs/security/trust-boundary.md）。
- 対応付けは宣言範囲の行単位。範囲を持たない自動生成の宣言は `E_ELAB` に分類される。
- `generate` はソースを再エラボレートせず、コンパイル済みの値を使う。`.olean` とバイナリの同一性照合は #46。
