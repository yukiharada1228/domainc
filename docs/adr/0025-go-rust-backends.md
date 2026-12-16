# ADR-0025: Go / Rust バックエンド（P7 / D18, D19）

- 状態: Accepted / 日付: 2026-12-17

## 決定
- `domainc generate --target go|rust` は、検証ゲートを通った**有限状態機械**（`VerifiedMachine`）から次を出力する。
  - Go: `package <stem>`。import なし、gofmt に適合。
  - Rust: 単一ファイル。std だけで、`-D warnings` でコンパイルが通る。
- 出力内容: 状態・コマンド・エラー・イベントの列挙、全組を明示した `Step`/`step`、`Events`/`events`、Decider なら `Evolve`/`evolve` と `Replay`/`replay`。
- Rust の `step` は網羅的な `match` で panic しない。Go は列挙外の値（型変換で作られた不正な値）に限って panic する。
- 識別子は先頭を大文字にして使う。大文字化で衝突する場合は拒否する。パッケージ名・モジュール名はファイル名の stem（英小文字・数字・`_`）。
- **検証**: 言語ごとの差分テストで、カーネル簡約で抽出した Lean の表と、各言語の実行結果（結果・イベント・replay）を全組で比較する（Order・Expense・OrderES）。形式検証は行っていない（`backend`/`emission` = not_verified）。
- 純粋関数（IR）は未対応で、明示的に拒否する（#67 で追跡）。

## 追記（#67、純粋関数の Go 出力）
- `--target go` は、純粋関数（IR）だけのエントリについて Go のパッケージを出力する。標準ライブラリ（`math/big`・`encoding/json`・`fmt`・`regexp`）だけを使う。
  - Nat/Int は `*big.Int`（演算ごとに新しい値を作り、不変として扱う）。Nat の減算は飽和。
  - 直積とレコードは `Pair`、和は `Sum`、Option、Result、リストはスライス、Enum は文字列。
  - 値の JSON 形式との相互変換と、呼び出し表 `Entries` を生成する。
- 状態機械と純粋関数の両方を持つエントリは、生成される型が衝突するため未対応（明示的に拒否）。
- 検証: testgen の fixture（Account・Ledger・Bank）と全 IR 構文のカバレッジ（不正入力 6 件の拒否を含む）を、Go 上で Lean の期待値と比較する。gofmt に適合し、`go vet` も通る。形式検証は行っていない。
- `--target rust` も純粋関数に対応した。std だけを使い、生成コードには、最小限の多倍長整数 `BigInt`（符号と 32 ビット桁で加減乗算・比較・10進変換）と JSON リーダを同梱する。`BigInt` は Python の任意精度整数を基準にしたランダムテスト（2^200 規模を含む 312 件）で検証した。コードは式中心（`if`・`match`・ブロック・`fold`）で、値は読み出しのたびに clone する。fixture（Account・Ledger・Bank）とカバレッジ（不正入力 6 件の拒否を含む）を Rust 上で比較し、`-D warnings` でもコンパイルが通る。

## 独立レビューを受けた改訂
- `--backend verified` は `--target typescript` でしか受け付けない（Go/Rust で backend・ir が verified と表示されてしまう欠陥を修正）。
- 同梱した Rust の JSON リーダを、JSON の文法に厳密にした（数値の文法、`\u` は16進4桁、サロゲートペア、文字列中の制御文字の拒否、制御文字のエスケープ）。
