# ADR-0035: `Option` へのパターンマッチと、リスト操作の `foldl` への展開（#110、#111）

- 状態: Accepted
- 日付: 2026-12-18

## 文脈
2 つ目の実ドメイン検証（在庫引当、#109）で、複数のエンティティ（SKU ごとの在庫、注文ごとの引当）を状態に持つと、次のものが必要になった。
- 検索結果で分ける `match findStock s sku with | none => … | some st => …`
- `List.find?` / `any` / `all` / `map` / `filter` / `++`

lowering の許可リストには、`Option` へのマッチ（ADR-0034 で明示的に拒否）とこれらの関数が含まれておらず、仕様が書けなかった。

## 決定
- **IR を拡張しない。** IR、`compile`、`compile_correct`、各 backend は変更しない。
- **`Option` へのマッチ**: `Option.casesOn` を、IR に既にある `caseOption` に lowering する。マッチャーの展開は ADR-0034 と同じ方法で行う。
- **リスト操作**: frontend で `foldl` に展開する（IR のリストの基本操作は `foldl` だけのまま）。
  - `map f xs` → `rev (foldl (fun acc x => f x :: acc) [] xs)`
  - `filter p xs` → `rev (foldl (fun acc x => if p x then x :: acc else acc) [] xs)`
  - `any p xs` / `all p xs` → `foldl (fun acc x => acc || p x) false xs` / `foldl (fun acc x => acc && p x) true xs`
  - `find? p xs` → `foldl (fun acc x => if p x then some x else acc) none (rev xs)`
  - `xs ++ ys`（`List.append`、または標準インスタンスの `HAppend`）→ `foldl (fun acc x => x :: acc) ys (rev xs)`
  - ここで `rev xs = foldl (fun acc x => x :: acc) [] xs`。
- **翻訳検証**: 展開した fold が元のライブラリ関数と等しいことを、補題として証明する。
  - 補題: `DomainC.Verified.ListDesugar`。`ToIR` には、アキュムレータを IR の型で書いた `_ir` 版を置く（`Ty.denote` は reducible ではないため）。
  - 翻訳検証のタクティックは、これらの補題で fold を元の関数に書き戻してから証明する。
  - 補題はすべてカーネルで検査される証明で、sorry / admit / native_decide / axiom は使わない。
- 再帰、`List` / `Nat` へのパターンマッチ、高階関数を引数に取る関数は、引き続き拒否する。

## 信頼境界と検証ステータス
- 信頼する側のコード（IR の意味論、`compile`、`compile_correct`、公理監査）は変わらない。
- 展開した lowering は、翻訳検証の対象になる。`ir=verified` になるのは、検証が通ったときだけ。
- 検証が通らない場合は `ir=not_verified` のまま、未解決のゴールを表示する（安全側の失敗）。
- emission は ADR-0030 のとおり not_verified。

## 検証
- フィクスチャ `Tests/Fixtures/Options.lean`、`Tests/Fixtures/ListOps.lean` は、翻訳検証が通る。
- 変異体は拒否される: `none` の分岐の値を変えたもの、`any` の初期値を変えたもの。
- `Tests/Lower.lean` の `viaMatch`、`lappend` は、拒否されることの確認から、評価値の確認に変えた。
- e2e では、Go / Rust backend のテストで fixture と一致することを確かめる。
