# ADR-0024: lowering の翻訳検証と合成（P6 / D17）

- 状態: Accepted / 日付: 2026-12-17

## 文脈
Lean の定義から IR への lowering（ADR-0013）は MetaM のプログラムで、一般的な正しさの証明は、Lean の式の意味論をモデル化する必要があり現実的でない。

## 決定（翻訳検証）
- `generate --backend verified` は、lowering した**各定義について**次の定理を Lean のソースとして生成し、worker 内でエラボレートしてカーネルに検査させる（`DomainC/Verified/Validate.lean`）。
  - `tv_i : ∀ x₁…xₙ, irᵢ.eval (.cons (ToIR.conv (x₁,…,xₙ)) .nil) = ToIR.conv (f x₁ … xₙ)`
    - `irᵢ` は lowering 結果の**型付き** IR 項。`ToIR` は Lean の値から IR の値への表現で、基本型・直積・和・Option・Except は `DomainC/Verified/ToIR.lean`、エントリの Enum と構造体のインスタンスと simp 補題は生成する。
  - `e2e_i : ∀ x…, evalJ (encEnv (.cons (ToIR.conv x) .nil)) (compile irᵢ) = some (encode _ (ToIR.conv (f x)))`（`tv_i` と `compile_correct` の**合成**）
- 証明はすべての定義に共通の 1 つのタクティック（simp・split・simp_all・omega）。**1 つでも失敗すれば `ir=not_verified`** のまま（警告 `W_IR_NOT_VALIDATED`）とし、何も仮定しない。成功時は義務 `ir.translation_validation` を記録し、全定理を公理監査する。
- `tv-selftest`: 本物の lowering は検証に通り、意図的に誤った lowering（withdraw の本体を同じ型の deposit の本体に差し替え）は拒否されることを、check.sh・CI で検査する。

## 範囲と限界
- これは**定義ごとの検証**で、lowering アルゴリズムの一般的な正しさの証明ではない。新しいエントリでは、タクティックが証明できない場合に `not_verified` になる（偽の verified にはならない）。
- **emission**（JExpr→TS テキストの印字器、プレリュード、コーデック）と、実際の JS エンジンとの対応は未検証。印字器とパーサの往復の検証は #65 で追跡する。
- Account の実績: `model=verified ir=verified backend=verified emission=not_verified`。

## 独立レビューを受けた改訂
- 検証した IR と出力した IR が同一であることを、定義ごとに確認する（異なれば ir=not_verified）。
- 検証用ソースではリストリテラル構文を使わない（worker 内で別のモジュールを読み込んだ後は、構文拡張が使えないため）。この問題で、Account の翻訳検証が失敗していたのを修正した。
- （#71）検証のタクティックは、生成器が知っている型の構造を使う。レコード型の引数（と畳み込みの要素・累積値）をフィールドに分解し、Enum のフィールドは構成子で場合分けする。畳み込みは `foldl_conv'` で要素ごとの可換性に帰着させる。これで Bank（Enum フィールドを持つレコード、レコードのリストの畳み込み）でも `ir=verified` になった。tv-selftest に Bank の変異（evolve がイベントを無視する）を加え、拒否されることを確認する。

## 追記（#186）: translation validation の並列化
- 変数（コマンド・イベントなど）の引数を 1 つだけ持つ定義は、構成子ごとの補題 `tv_i_k` を証明し、`tv_i` を `cases` とそれらの `exact` で組み立てる。`tv_i`・`e2e_i`・`tvc_i` の文（検査する主張）は変わらない。
- 検証ファイルは `set_option Elab.async true` で elaborate する。別々の定理の証明が並列に検査される。信頼境界は変わらない: すべての定理はカーネルで検査され、`tv_i` / `e2e_i` は従来どおり環境から取り出して axiom の監査を通す（失敗した証明は欠落または `sorryAx` として拒否される）。非同期の証明のエラーもメッセージに集める（tv-selftest で確認）。
- 効果（5 回の中央値、ローカル macOS、交互に実行）: 在庫・予約 30.3 → 16.8 秒、承認 17.0 → 9.0 秒。
