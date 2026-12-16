# ADR-0025: Go / Rust バックエンド（P7 / D18, D19）

- 状態: Accepted / 日付: 2026-12-17

## 決定
- `domainc generate --target go|rust` は、検証ゲートを通った**有限状態機械**（`VerifiedMachine`）から次を出力する。
  - Go: `package <stem>`。import なし、gofmt に適合。
  - Rust: 単一ファイル。std だけで、`-D warnings` でコンパイルが通る。
- 出力内容: 状態・コマンド・エラー・イベントの列挙、全組を明示した `Step`/`step`、`Events`/`events`、Decider なら `Evolve`/`evolve` と `Replay`/`replay`。
- Rust の `step` は網羅的な `match` で panic しない。Go は列挙外の値（型変換で作られた不正な値）に限って panic する。
- 識別子は先頭を大文字にして使う。大文字化で衝突する場合は拒否する。パッケージ名・モジュール名はファイル名の stem（英小文字・数字・`_`）。
- **検証**: 言語ごとの差分テストで、カーネル簡約で抽出した Lean の表と、各言語の実行結果（結果・イベント・replay）を全組で比較する（Order・Expense・OrderES）。形式検証は行っていない（`backend`/`emission` = not_verified）。
- 純粋関数（IR）は未対応で、明示的に拒否する（#67 で追跡）。
