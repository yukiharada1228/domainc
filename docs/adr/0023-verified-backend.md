# ADR-0023: 検証済みバックエンド（P6 / D16）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `DomainC/Verified/JS.lean` に TypeScript/JavaScript のサブセットの**値（`JVal`）・式（`JExpr`）・意味論（`evalJ`）**を Lean で定義した。値は bigint・boolean・null・文字列・配列（タプル）・`_tag` 付きのオブジェクト。式は変数・リテラル・タプル・添字・タグ付きオブジェクト・二項/単項演算（飽和減算 `natSub` を含む）・三項演算・`let`・タグによる場合分け・関数呼び出し。
- `compile : Expr Γ τ → JExpr` と、**意味保存の定理** `compile_correct`:
  `enumsWf e = true → evalJ (encEnv ρ) (compile e) = some (encode τ (e.eval ρ))`
  を、IR の**全構文**についてカーネルで証明した（公理は propext・Classical.choice・Quot.sound。いずれも許可リスト内）。`enumsWf`（Enum の比較はコンストラクタ名が重複しない型に限る）は、`checkDef` の整形式性検査で保証され、出力の直前にも検査する。
- `domainc generate --backend verified` は、純粋関数（IR）だけのエントリについて、証明済みの `compile` が出力した `JExpr` を TS に印字する。manifest は `backend=verified`、義務 `backend.compile_correct`（公理監査済み）を記録する。状態機械を含むエントリは対象外として拒否する（終了コード 3）。
- 検証済みバックエンドの実行時表現: レコードは中身のタプル、Nat は `bigint`（ブランドなし）。入出力の JSON コーデック（境界）は**検証の対象外**で、既存の値 JSON 形式と互換。

## 証明されていないこと
- **emission**（`JExpr` から TS テキストへの印字器、即時関数への変換、プレリュードの `natSub` とコーデック）と、**実際の JS エンジンが `evalJ` と一致すること**。どちらも差分テスト（カバレッジ 25 件、Account の fixture 108 件）による補助的な確認。
- **ir**（Lean の定義から IR への lowering の意味保存）は D17（#27）の範囲。`ir=not_verified` のまま。
- 既定のバックエンド（読みやすい文の形式）は検証の対象外（`backend=not_verified`）。

## 独立レビューを受けた改訂（P5〜P7）
- 印字器のバグ: アロー関数の本体がオブジェクトリテラル（`some`・`ok`・`none` など）になると `{` がブロックとして解釈され、不正な TS や `undefined` を返す JS になっていた。本体を必ず括弧で囲むよう修正し、カバレッジに回帰ケース（let・case の束縛・fold の本体がコンストラクタ）を追加した。証明済みの `JExpr` と印字した TS が食い違いうることを示す例であり、emission が not_verified である理由の 1 つ。

## 追記（#186）: translation validation の並列化
- 変数（コマンド・イベントなど）の引数を 1 つだけ持つ定義は、構成子ごとの補題 `tv_i_k` を証明し、`tv_i` を `cases` とそれらの `exact` で組み立てる。`tv_i`・`e2e_i`・`tvc_i` の文（検査する主張）は変わらない。
- 検証ファイルは `set_option Elab.async true` で elaborate する。別々の定理の証明が並列に検査される。信頼境界は変わらない: すべての定理はカーネルで検査され、`tv_i` / `e2e_i` は従来どおり環境から取り出して axiom の監査を通す（失敗した証明は欠落または `sorryAx` として拒否される）。非同期の証明のエラーもメッセージに集める（tv-selftest で確認）。
- 効果（5 回の中央値、ローカル macOS、交互に実行）: 在庫・予約 30.3 → 16.8 秒、承認 17.0 → 9.0 秒。
