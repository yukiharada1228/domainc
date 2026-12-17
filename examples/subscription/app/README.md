# Subscription app（生成コードの利用例）

`domainc` が生成した TypeScript を、外部依存なしでドメイン層として使う小さなアプリです。

- `generated/`: `domainc generate` の出力（コミットしない。テストのたびに生成する）
  - `generated/default/subscription.ts`: default backend
  - `generated/verified/subscription.ts`: verified backend（`backend=verified`、`ir` は翻訳検証の結果による。`emission` は not_verified）
- `src/store.ts`: メモリ上のイベントストア（楽観的並行制御つき）。永続化は domainc の対象外なので、アプリ側で書く
- `src/service.ts`: コマンドを受け取り、履歴を `replay` して `decide` を呼び、イベントを追記するアプリケーションサービス
- `test/app.test.ts`: シナリオテスト、両 backend の一致、ランダム操作での不変条件（返金総額 ≤ 課金総額）の確認

実行方法（リポジトリのルートから、`tests/ts` の tsc を使う）:

```sh
bin/domainc generate --entry Domain.Subscription --out examples/subscription/app/generated/default
bin/domainc generate --entry Domain.Subscription --backend verified --out examples/subscription/app/generated/verified
tests/ts/node_modules/.bin/tsc -p examples/subscription/app/tsconfig.json
node --test examples/subscription/app/dist/test/app.test.js
```

CI では e2e テスト `TestSubscriptionApp` がこの手順を実行します。
