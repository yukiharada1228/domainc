# ADR-0013: 許可リスト方式の Frontend lowering（D08）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- worker は、監査と同じ `.olean` 環境で、エントリに**明示登録された宣言**（`irDecls`）だけを MetaM で IR（`UExpr`）へ lowering し、`checkDef` で再型検査する。任意の Lean 関数のトランスパイルはしない。
- 受理する形は `DomainC/Frontend/Lower.lean` の冒頭に列挙したものに限る。算術・比較は**標準インスタンスと構文的に一致する場合のみ**受理し、独自インスタンスや型クラスメソッドは拒否する。
- `decide p`・`if p then …` は任意の `Decidable p` インスタンスを受理する。`Decidable p` は subsingleton なので、得られる Bool は `p` だけで決まり、意味は変わらない。`BEq` は `instBEqOfDecidableEq` 由来に限って受理する。
- 構造体は右結合の Product に、パラメータなし・全コンストラクタが無引数の帰納型は Enum に lowering する。多引数関数は引数を Product にまとめる。
- 拒否するもの: 再帰（`brecOn`・`rec`・`casesOn`・`WellFounded.fix`）、`match`（未対応。matcher を検出して専用の診断を出す）、ラムダ・高階関数、暗黙引数・インスタンス引数、ユニバース多相、`partial`/opaque 定義、IO・String・List、許可リスト外のライブラリ定数。診断には宣言の `module:line:column` を付ける（終了コード 3）。
- プロトコル: lowering の失敗は `unsupported`。モデル証明が通っていれば `verification.model=verified` のまま返す（CLI は verified と unsupported の組み合わせを正当とみなす）。

## 未証明・残課題
- lowering の意味保存（Lean の関数 = `Expr.eval ∘ lower`）は**未証明**。テストでは、lowering 後の IR を評価し、期待値と比較している（Lean 自身の評価結果とも一致を確認）。証明は D17（#27）で扱う。`ir` ステータスは `not_verified` のまま。
- 診断の位置は**宣言単位**（宣言の開始位置）で、部分式の位置ではない。elaboration 後の Expr は位置情報を持たないため。
- `match` は未対応。必要になった時点で Sub-issue として起票する。
