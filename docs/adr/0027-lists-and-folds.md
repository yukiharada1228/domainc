# ADR-0027: リストと構造的な畳み込み（P7 / D20）

- 状態: Accepted / 日付: 2026-12-17

## 決定
- IR に `Ty.list a` と、`nil`・`cons`・`foldl step init xs` を追加した。リストを分解する手段は**構造的な `foldl` だけ**とし、評価は全域のまま（一般の再帰は引き続き拒否）。`step` の中では変数 0 が要素、変数 1 が累積値。
- lowering は `[]`・`x :: xs`（リストリテラル）・`List.foldl`（ラムダは引数 2 つ）・`List.length`（`foldl` に展開）を受け付ける。`++` や名前付き関数をそのまま渡す `foldl`（`Nat.add`）などは許可リスト外として拒否する。
- TS（既定）: `ReadonlyArray<T>` と `for…of` ループ。検証済みバックエンド: `[x, ...xs]` と `reduce`。値の JSON 形式は配列。testgen は空・1 要素・2 要素の組み合わせを生成する。
- **検証の拡張**: `compile_correct` を `nil`/`cons`/`foldl` に拡張し、`foldl` はリストの帰納法の補題 `foldlM_encode` で証明した（カーネルで検査、許可公理のみ）。翻訳検証の汎用タクティックに `List.foldl_map` と、基本型の `ToIR.conv = id` を追加し、Ledger（合計・件数・差額・順次出金）でも `ir=verified` になった。
- strict の `noUnusedLocals`・`noUnusedParameters` に対応するため、使われないかもしれない束縛は `_` 始まりの引数にするか、`void x;` を添える。

## 残課題
- 文字列や、より豊かな Value Object（スマートコンストラクタの自動生成など）は未対応。
- Go/Rust の純粋関数は #67。
