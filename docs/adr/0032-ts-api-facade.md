# ADR-0032: TypeScript 生成物に、アプリ向けの位置引数 API（façade）を追加する（#84）

- 状態: Accepted
- 日付: 2026-12-17

## 文脈
実ドメイン検証（#78）で、生成 TS をアプリのドメイン層として使いにくい点が分かった。
- 型が毎回インラインで展開され、名前付き型がない
- 引数が 1 つのタプルにまとめられている
- verified backend はレコードを入れ子のタプルで公開している
- デコーダの名前が `dec0` のような番号で、意味が分からない

## 決定
- 既存の「ワイヤ形式」の export（`Domain_X_f(arg)`、`decode_…` / `encode_…`）は変えない。コーデックと差分テストはこの形式を使い続ける。
- その上に façade を追加する（`DomainC/Backend/TSApi.lean`、両方の TS backend で共通）。
  - エクスポートされたシグネチャから到達できるレコードと enum に `export type` を付ける。名前は Lean 名の最後の成分。予約語・組み込みと衝突する場合や重複する場合は、マングルした完全名（例: `Error` → `Domain_Bank_Error`）にする。
  - 定義ごとに、Lean 名の最後の成分を関数名とし、Lean の引数名を使った位置引数の関数を出力する（引数がない定義は `export const`）。名前を一意に付けられない場合は出力せず、コメントで知らせる。
  - verified backend では、オブジェクト形式とタプル表現を `toRep` / `fromRep` で変換して、証明済みの関数を呼ぶ。
  - `domaincApi`（ワイヤ名 → 関数名と引数の数）を公開する（ツールやテスト用）。
- 引数名は lowering で `Def.paramNames` に記録する。印字にだけ使い、意味論には関わらない。

## 検証ステータス
façade は印字された再パックだけで、意味を持たない。emission と同じく **not_verified**（ADR-0030）。`backend=verified` が保証する範囲（証明済みの `compile` の出力）は変わらない。

## 検証
- `tests/differential/api_harness.mjs`: testgen の fixture（Bank 326 件）を default / verified 両方の façade で実行し、Lean の参照値と一致すること
- 生成 TS が strict な `tsc` を通ること（Account / Ledger / Bank / Order / Expense）
