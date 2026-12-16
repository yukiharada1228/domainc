# ADR-0002: Lean 4 が意味論・証明・コード生成を担当

- 状態: Accepted / 日付: 2026-12-16

## 決定
構文解析・型検査・証明・遷移表（将来はIR）構築・TypeScript/Mermaid 生成はすべて Lean 側（`compiler/`）で行う。Lean worker（`domainc-worker`, Lake executable）が唯一の意味論の持ち主である。

## 理由
証明対象と生成元を同一の Lean 定義にすることで、二重の手書き仕様（計画書 §5 で禁止）を避ける。P1 では TS/Mermaid ともに `Machine.table`（`step` の評価から導出）から生成する。

## 帰結
- 生成器そのもの（エミッタ）は**未検証**。`backend`/`emission` は `not_verified` と記録する（ADR-0005）。
- Lean のコンパイル済みコードがカーネル定義と一致することは信頼仮定（`@[implemented_by]`/`@[extern]` が仕様に混入しない前提）。P3 の公理監査拡張で検査対象にする（残課題）。
