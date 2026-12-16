# ADR-0004: 型付きIRの段階導入（P1 は有限列挙方式）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- P1 は計画書 §5 に従い、通常の Lean 型・関数で書いた有限状態機械（`DomainC.Machine`）を対象とする。状態・Command は `FiniteEnum`（完全性・重複なし・識別子の重複なしを**証明フィールド**として持つ）で列挙し、遷移表は `step` の評価から導出する。
- 処理対象は `compiler/Registry.lean` に**明示登録**されたエントリのみ。任意の Lean 関数のトランスパイルではない。P1 は登録済み仕様を worker にコンパイル時に組み込む（ユーザープロジェクトの動的読み込みは P2/P4 の課題）。
- 型付き IR（`Expr : Context → Ty → Type`）は P2（Issue D07）で導入する。IR は CLI・バックエンドに依存しない。

## 帰結
- `Registry` は `Order` と負例フィクスチャ `Test.SorryOrder` を import する。`DomainC` ライブラリ本体は例に依存しない（依存方向: Registry → Order → DomainC）。
