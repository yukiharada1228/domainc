# ADR-0034: データを持つコンストラクタ（variant）とパターンマッチの lowering（#82）

- 状態: Accepted
- 日付: 2026-12-17

## 文脈
実ドメイン検証（#78）で、イベントを `| charged (amount : Nat) | refunded (amount : Nat) | cancelled` のような帰納型で書けなかった。kind enum とすべてのフィールドを持つレコードで書くしかなく、使わないフィールドにダミー値を入れる必要があり、不正な組み合わせを型で排除できなかった。

## 決定
- **IR を拡張しない。** variant は既存の型で表す: `named T [c₁, …, cₙ] (sum A₁ (sum A₂ … Aₙ))`。各 `Aᵢ` はコンストラクタのフィールドのレコード `named T.cᵢ [fields] (積)`。`named` は透過的なラッパーなので、意味論、`compile_correct`、検証済みの中核（JExpr）は変わらない。`Ty.isVariant` がこの形（2 つ以上の選択肢、積に分解できない）を判定する。レコードとは区別できる。
- **lowering（許可リスト方式は維持）**
  - 対象: パラメータも添字も持たない非再帰の帰納型で、コンストラクタが 2 つ以上あり、少なくとも 1 つがデータを持ち、フィールドの型が前のフィールドに依存しないもの。
  - コンストラクタの適用は和への注入（`inl` / `inr`）になる。
  - `T.casesOn` は、variant では入れ子の `caseSum`、enum では `if` の連鎖、structure では射影の `let` になる。
  - `match` は Lean が作るマッチャー（`match_<n>`）を定義どおり展開し、`casesOn` として lowering する。worker が読み込む環境ではマッチャーの拡張情報がないため、名前でも識別する。展開は定義上の等式なので意味は変わらず、結果は翻訳検証で確かめる。
  - 再帰型（Nat、List）とパラメータを持つ型（Option など）へのパターンマッチは、引き続き拒否する（専用のメッセージを出す）。
    - 追記（2026-12-18）: `Option` へのマッチは ADR-0035 で許可した（`caseOption` に lowering）。
- **翻訳検証**: variant の `ToIR` インスタンス（コンストラクタごとの注入）と simp 補題を生成し、引数を `rcases` でコンストラクタとフィールドに分け、enum のフィールドを場合分けする。
- **出力**: JSON とコーデックは、variant を入れ子の和として扱う（ワイヤ形式）。TS の façade は、variant を `kind` で判別する共用体（`{ kind: "charged"; amount: Nat } | …`）として公開する。ワイヤ形式との変換は `apiIn` / `apiOut` が行う（variant を含むシグネチャがあるときだけ出力する）。

## 検証ステータス
変わらない。lowering は翻訳検証の対象（`ir=verified` は検証が通ったときだけ）。façade と JSON の印字は emission として not_verified（ADR-0030）。

## 検証
- lowering テスト: コンストラクタ、`match`（ワイルドカード、ネストしたパターン）、`casesOn` の直接利用、enum / structure への `match`、Nat と Option への `match` の拒否
- 翻訳検証: `Tests/Fixtures/Variants.lean`（variant の引数と結果、enum フィールドのネストしたパターン、variant のリストの畳み込み）。変異体は拒否される
- e2e `TestVariants`（テスト用 worker の `Test.Variants`）: default / verified の TS、Go、Rust の fixture 実行、façade の差分テスト、判別共用体での手書きの受け入れテスト。verified backend は `ir=verified`
