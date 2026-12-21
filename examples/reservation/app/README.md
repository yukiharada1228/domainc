# Reservation app（在庫・予約。パッケージだけで書いた利用者のプロジェクト）

在庫と予約を、展開した domainc のパッケージだけを使って、リポジトリの外のディレクトリで書いた例です（承認ワークフロー `examples/approval` より大きいドメイン。#172）。domainc のコンパイラは編集していません。`domainc.toml` に `--compiler-dir` も書いていません（ADR-0039）。

- 予約の状態 5 つ（held / confirmed / fulfilled / cancelled / expired）、コマンド 8 つ、失敗の種類 12 個
- `../spec/Reservation.lean`: 仕様と証明（安全性の定理 12 個）
  - 予約数は在庫数を超えない（`no_oversell`）
  - 商品の SKU・予約 ID は一意（`skus_unique`・`bookings_unique`）
  - 仮押さえは空き在庫があるときだけ成功する（`hold_requires_stock`）
  - 同じ顧客は同じ商品に有効な予約を 2 つ持てない（`no_double_booking`）
  - 確定は期限前の仮押さえだけ（`confirm_before_deadline`）、失効は期限を過ぎた仮押さえだけ（`expire_requires_due`）
  - 終わった予約に対するコマンドは、すべて失敗する（`closed_frozen`）
- `src/service.ts`: 倉庫ごとの履歴を `replay` して `decide` を呼び、イベントを追記するアプリケーションサービス（`src/store.ts` は楽観的並行制御つきのイベントストア）
- `src/walk.ts`: TS・Go・Rust で共通の乱択ウォーク（mulberry32、整数演算だけ、1 ステップに 8 回の抽選）
- `test/app.test.ts`:
  - 2 つの backend それぞれでのシナリオ
  - ランダムウォーク 200 本 × 60 ステップ。毎ステップ、不変条件（売り越しなし、予約数 = 有効な予約の数量の合計、二重予約なし、ID の一意性、時刻が戻らない）、両 backend の一致を確かめ、8 コマンドすべてが 20 回以上受理されることを確かめる
  - testgen の decide / evolve / replay の fixture の全件を、façade の型（`decodeState` など）経由で照合する
- `test/trace.ts`: 3 言語の照合用のトレース（各ステップの抽選と判定、最終状態を wire JSON で）
- `../goapp`（Go 標準ライブラリだけ）と `../rsapp`（rustc と std だけ）: 同じイベントストア・サービス・テスト。`go run ./cmd/trace` と `./app trace` が同じトレースを出す

予約数 = 有効な予約の数量の合計、はテストで確かめている性質で、Lean では証明していません（証明しているのは予約数 ≤ 在庫数）。Go / Rust の出力と façade は not_verified です（ADR-0030・ADR-0040）。

実行方法（`examples/reservation` で。`domainc` は、展開したパッケージの `bin/domainc` に PATH を通したもの）:

```sh
domainc verify
domainc generate --out app/generated/default
domainc generate --backend verified --out app/generated/verified
domainc testgen --out fixtures
tsc -p app/tsconfig.json && node app/dist/test/app.test.js
domainc generate --target go --out goapp/reservation
(cd goapp && go vet ./... && go test ./...)
domainc generate --target rust --out rsapp/gen
(cd rsapp && rustc --edition 2021 -D warnings -o app main.rs && ./app)
```

`scripts/user-smoke.sh` が、パッケージを展開した一時ディレクトリでこの手順をすべて実行し、3 言語のトレースが一致することを確かめます。
