# ADR-0020: testgen（D13）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `domainc testgen --entry X [--out fixtures]` は、**検証ゲートを通ったエントリだけ**を対象に fixture の JSON を出力する（`generate` と同じ staging→検査→公開の経路、manifest の target は `fixtures`）。
- 状態機械: 遷移表の全行（結果とイベント）。表はカーネル簡約で抽出したもの。
- 純粋関数（IR）: 型ごとの境界値（Nat: 0, 1, 2, 2^53+1 / Int: −(2^53+1), −1, 0, 1, 2 / Enum: 全コンストラクタ / Sum・Option・Result: 全バリアント / Record: フィールド名をキーとする）の直積を、定義ごとに 64 件で打ち切る。期待値は Lean の IR 評価器で計算する。bigint は十進文字列（ADR-0006）。
- `tests/differential/fixture_runner.mjs` が生成コードで fixture を実行し、期待値との一致、決定性、入力が変わらないこと、出力の Nat が非負であることを検査する。
- fixture は**仕様との整合性**を検査するもので、業務要件そのものの妥当性は確認しない。妥当性は手書きの受入テストで確認する（計画書 §13。E2E の Account・Expense の手書き期待値がこれにあたる）。
