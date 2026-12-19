# Booking app（プロジェクト側のドメインの利用例）

会議室予約のドメインを、domainc のコンパイラを編集せずに、このディレクトリ（利用者のリポジトリを想定）の `domainc.toml` で登録しています（#83、ADR-0033）。生成した TypeScript を、外部依存なしのドメイン層として使います。

- `../domainc.toml`: `[trust] run_project_lean = true` と `[[domain]]`
- `../spec/Booking.lean`: 仕様と証明（同じ部屋の予約は重ならない、ID は一意、利用者ごとの上限、範囲は空でない）
- `src/service.ts`: 履歴を `replay` して `decide` を呼び、イベントを追記するアプリケーションサービス
- `test/app.test.ts`: シナリオ、両 backend の一致、ランダム操作（200 本 × 40 ステップ）での不変条件

実行方法（`examples/booking` で。`DOMAINC_COMPILER_DIR` はビルド済みのコンパイラのディレクトリ）:

```sh
export DOMAINC_COMPILER_DIR=/path/to/domainc/compiler
domainc verify   --entry Booking
domainc generate --entry Booking --out app/generated/default
domainc generate --entry Booking --backend verified --out app/generated/verified
/path/to/tsc -p app/tsconfig.json
node app/dist/test/app.test.js
```

CI では e2e テスト `TestBookingApp` が、このディレクトリを一時ディレクトリにコピーして同じ手順を実行します。
