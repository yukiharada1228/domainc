# ADR-0012: 型付き IR（P2 / D07）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `DomainC.IR.Ty` は計画書 §6 の閉じた型集合（Bool, Unit, Nat, Int, Enum, Product, Sum, Option, Result）のみ。String・List・再帰型は追加しない。Record は `Ty.named`（フィールド名付きの包み、denote は中身の Product と同一）で表す（#49）。
- `Expr : Ctx → Ty → Type` は**内在的に型付け**された de Bruijn 表現。型の合わない項は構築できない。
- 演算は `BinOp a b c` / `UnOp a b` に型と意味（`eval`）を 1 か所で定義。`Nat` 減算は Lean と同じ飽和減算。除算・剰余は**表現できない**（§9）。
- 関数呼び出し: 型付き `Expr.call` は型検査済みの閉じた単項関数本体を参照する（メモリ上は共有）。シリアライズ形式（`irVersion: 2`、#50）は**定義表**で、`callRef` は安定 ID で参照する。各定義は表の中で**自分より前の定義だけ**を呼べる（`checkModule`）ので、呼び出しグラフは非循環。本体は一度だけ型検査される。菱形の呼び出しグラフでもサイズは定義数に対して線形（テスト: 41 段の連鎖）。多引数は Product で渡す。
- lowering は呼び出し先をメモ化し、1 つの表を共有する。エントリ以外の補助関数は `export: false`。
- `Expr.eval : Expr Γ τ → Env Γ → τ.denote` は構造的再帰の全域関数で、参照意味論とする（§9.1-1）。
- シリアライズは型なしの `UExpr`（JSON、`irVersion: 2`、定義ごとの安定 ID と export フラグ）。読み込み時に `check` で必ず再型検査し、宣言した結果型とも照合する。Nat/Int リテラルは十進文字列（ADR-0006）で、正規形以外（`01`、`-0`、JSON 数値）は拒否する。
- IR モジュールは `DomainC.IR.*` と `Lean.Data.Json` 以外を import しない（`scripts/check.sh` で検査）。

## 証明されていないこと（残課題）
- `check Γ (erase e) = ok ⟨τ, e⟩`（消去と型検査の往復）は**テストのみ**で、未証明。
- JSON の往復（`fromJson ∘ toJson = id`）もテストのみ。
