# ADR-0037: verified backend の TS façade で `Nat` をブランド付きの型にする（#115）

- 状態: Accepted
- 日付: 2026-12-18
- 関連: ADR-0032（TS の公開 API façade）

## 文脈
- default backend の TS は、`Nat` を `bigint & { readonly __brand: "Nat" }` として公開する。
- verified backend の façade は、`Nat` を素の `bigint` として公開していた。
- そのため、一方の `State` 型を受け取る補助関数に、もう一方の `replay` の結果を渡すと、strict な tsc でエラーになった。backend を切り替えられるアプリが書けなかった。

## 決定
- verified backend の façade でも、`export type Nat = bigint & { readonly __brand: "Nat" }` を宣言する。façade の入力と出力の型で、`Nat` にこの型を使う。名前 `Nat` は予約語に加える。
- 公開 API の型の変更（仕様の変更）だが、両 backend で同じ型になる方向の変更。
  - 入力: ブランド付きの値は `bigint` に代入できるので、既存の呼び出しはそのまま動く。
  - 出力: 型が厳しくなるので、素の `bigint` のリテラルとの比較には、`Nat` への変換が必要になる。

## 信頼境界と検証ステータス
- 型だけの変更。実行時の値、JExpr、`compile_correct` の対象は変わらない。
- façade と TS の印字は、ADR-0030 のとおり emission として not_verified。

## 検証
- Subscription のアプリのテストに、verified の `replay` の結果を default の型の変数に代入する行を追加した（型検査で確かめる回帰テスト）。
- 在庫引当のアプリのテストでは、補助関数 `stockOf(s: D.State, …)` に、両 backend の状態を型のキャストなしで渡している。
