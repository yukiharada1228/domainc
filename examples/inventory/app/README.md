# Inventory app（生成コードの利用例）

`domainc` が生成した TypeScript を、外部依存なしでドメイン層として使う小さなアプリです。

- `generated/`: `domainc generate` の出力（コミットしない。テストのたびに生成する）
  - `generated/default/inventory.ts`: default backend
  - `generated/verified/inventory.ts`: verified backend（`backend=verified`、`ir` は翻訳検証の結果による。`emission` は not_verified）
- `src/store.ts`: メモリ上のイベントストア（楽観的並行制御つき）。永続化は domainc の対象外なので、アプリ側で書く
- `src/service.ts`: コマンドを受け取り、履歴を `replay` して `decide` を呼び、イベントを追記するアプリケーションサービス
- `test/app.test.ts`: シナリオテスト、両 backend の一致、ランダム操作（200 本 × 40 ステップ）での不変条件（SKU ごとの引当済み ≤ 在庫数、注文 ID の一意性、引当が引当済み数に含まれること）と両 backend の一致の確認

実行方法（リポジトリのルートから、`tests/ts` の tsc を使う）:

```sh
bin/domainc generate --entry Domain.Inventory --out examples/inventory/app/generated/default
bin/domainc generate --entry Domain.Inventory --backend verified --out examples/inventory/app/generated/verified
tests/ts/node_modules/.bin/tsc -p examples/inventory/app/tsconfig.json
node --test examples/inventory/app/dist/test/app.test.js
```

CI では e2e テスト `TestSubscriptionApp` がこの手順を実行します。
