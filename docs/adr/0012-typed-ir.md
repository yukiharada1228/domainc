# ADR-0012: 型付き IR（P2 / D07）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `DomainC.IR.Ty` は計画書 §6 の閉じた型集合（Bool, Unit, Nat, Int, Enum, Product, Sum, Option, Result）のみ。String・List・再帰型は追加しない。Record は名前付き Product として P2/D09 で扱う。
- `Expr : Ctx → Ty → Type` は**内在的に型付け**された de Bruijn 表現。型の合わない項は構築できない。
- 演算は `BinOp a b c` / `UnOp a b` に型と意味（`eval`）を 1 か所で定義。`Nat` 減算は Lean と同じ飽和減算。除算・剰余は**表現できない**（§9）。
- 関数呼び出しは「名前付きの閉じた単項関数本体を項に埋め込む」形（`call`）。呼び出しグラフは構成上非再帰。多引数は Product で渡す。
- `Expr.eval : Expr Γ τ → Env Γ → τ.denote` は構造的再帰の全域関数で、参照意味論とする（§9.1-1）。
- シリアライズは型なしの `UExpr`（JSON、`irVersion: 1`、定義ごとの安定 ID）。読み込み時に `check` で必ず再型検査し、宣言した結果型とも照合する。Nat/Int リテラルは十進文字列（ADR-0006）で、正規形以外（`01`、`-0`、JSON 数値）は拒否する。
- IR モジュールは `DomainC.IR.*` と `Lean.Data.Json` 以外を import しない（`scripts/check.sh` で検査）。

## 証明されていないこと（残課題）
- `check Γ (erase e) = ok ⟨τ, e⟩`（消去と型検査の往復）は**テストのみ**で、未証明。
- JSON の往復（`fromJson ∘ toJson = id`）もテストのみ。
