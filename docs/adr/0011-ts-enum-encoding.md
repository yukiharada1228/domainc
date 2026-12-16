# ADR-0011: 列挙の TypeScript 表現

- 状態: Accepted / 日付: 2026-12-16

## 決定
- ペイロードを持たない列挙（状態・Command・エラー）は文字列リテラルの union（`"draft" | "submitted" | …`）で表す。判別はリテラル値自体がタグとなる。ペイロード付きの和型（P2 以降）は `_tag` フィールドを持つタグ付き union とする。
- `Result` は計画書 §9 の形（`_tag: "Ok" | "Error"`、`readonly`）。
- `step` は全 |State|×|Command| の組を明示的な `switch` で出力し、遷移表と 1 対 1 に対応させる。生成関数は新しいオブジェクトを返し、入力を変更しない。
- 識別子は ASCII `[A-Za-z][A-Za-z0-9]*` に制限し、TS 予約語・`Result` 等の衝突名・Mermaid キーワードを**拒否**する（マングリングしない）。Unicode も拒否。
