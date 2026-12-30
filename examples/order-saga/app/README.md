# Order saga app（Saga の進行役を Decider として書いた例。ADR-0066）

注文 → 在庫の確保 → 決済 → 出荷を、データを別々に持つサービスにまたがって進め、決済が断られたら確保した在庫を戻す（補償）Saga です。進行役の判断（`decide` / `evolve` / `replay`）と、イベントから参加サービスへの依頼への対応（`outgoing`）は生成コードで、このディレクトリのコードは読む・追記する・送るだけです。

- `../domainc.toml`: `[trust] run_project_lean = true` と `[[domain]]`（プロジェクト側のドメイン。ADR-0033）
- `../spec/Saga.lean`: 仕様と証明（送った依頼は段階の計画にちょうど等しい、補償は確保した数量を戻す、出荷は決済の成功のあとだけ、終わった Saga に中途半端な手順が残らない、返事の重複は何も送らない、など）
- `src/store.ts`: メモリ上のイベントストア（注文ごとのストリーム、版を条件とする追記、全体の位置）
- `src/saga.ts`: 進行役（履歴を `replay` して `decide`、追記）と中継（イベントストアを位置の順に読み、`outgoing` で依頼を送り、送ったあとにチェックポイントを保存する。少なくとも 1 回の配信）
- `src/participants.ts`: 在庫・決済の模擬。データを別に持ち、同じ依頼 ID（イベントの位置）には前と同じ返事を返す
- `test/app.test.ts`: 正常な流れ、補償、確保の拒否、返事の重複、中継のクラッシュ、拒否、ランダムな返事での性質と両 backend の一致

実行方法（`examples/order-saga` で）。`domainc` は、展開したパッケージ、またはリポジトリの `bin/domainc` です。

```sh
domainc verify   --entry Saga
domainc generate --entry Saga --out app/generated/default
domainc generate --entry Saga --backend verified --out app/generated/verified
domainc graph    --entry Saga --abstract        # Saga の状態機械（Mermaid）
/path/to/tsc -p app/tsconfig.json
node app/dist/test/app.test.js
```

配信（依頼と返事が届くこと）、参加サービスの正しさ、時間切れは証明の範囲外です（ADR-0066 §3）。CI では e2e テスト `TestOrderSagaApp` が、このディレクトリを一時ディレクトリにコピーして同じ手順を実行します。
