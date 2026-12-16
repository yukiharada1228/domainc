# ADR-0022: FiniteEnum の自動導出（D23）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `derive_finite_enum T` コマンドを用意した（`DomainC/Model/Derive.lean`）。Lean の deriving ハンドラ（`initialize` で登録する）ではなく、コマンドのエラボレータにした。導入元のモジュールで初期化コードを実行する必要がなく、import するだけで使える。
- 対象: パラメータ・インデックス・ユニバースパラメータがなく、全コンストラクタが引数を取らない帰納型。生成するのは手書きと同じインスタンスで、`ident` はコンストラクタ名の**文字列リテラル**（ADR-0016 の抽出の要件）、証明フィールドは `decide` によりカーネルで検査される。
- 対象外の型（例: `Command.approve (r : Role)`）は明示的なエラーにする（`#guard_msgs` で検査）。それらは手書きのインスタンスを使う。
- Expense の `State`/`Error`/`Event` を導出に置き換えても、golden（TS・Mermaid・manifest）はバイト単位で変わらなかった。
