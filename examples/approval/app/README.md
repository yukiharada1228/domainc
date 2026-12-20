# Approval app（承認ワークフロー。パッケージだけで書いた利用者のプロジェクト）

経費などの承認ワークフローを、展開した domainc のパッケージだけを使って、リポジトリの外のディレクトリで書いた例です。domainc のコンパイラは編集していません。`domainc.toml` に `--compiler-dir` も書いていません（ADR-0039）。

- `../domainc.toml`: `[trust] run_project_lean = true` と `[[domain]]`
- `../spec/Approval.lean`: 仕様と証明
  - 同じ承認者は二重に承認しない（`no_double_approval`）
  - 申請者は自分の申請を承認できない（`no_self_approval`）
  - 確定した申請は、金額で決まる数の承認を持つ（`finalized_has_quorum`。10 万未満は 1 名、それ以上は 2 名）
  - 確定は、保留中で承認がそろったときだけ成功する（`finalize_requires_quorum`）
  - 差し戻すと承認は無効になる（`sendBack_voids`）
  - 確定した申請に対するコマンドは、すべて失敗する（`finalized_frozen`）
  - ID は一意（`ids_unique`）
- `src/service.ts`: 履歴を `replay` して `decide` を呼び、イベントを追記するアプリケーションサービス
- `test/app.test.ts`: 2 つの backend それぞれでのシナリオと、ランダムウォーク（200 本 × 40 ステップ）。ウォークでは、不変条件、両 backend の一致、コマンドの種類ごとの受理回数を確かめる

実行方法（`examples/approval` で。`domainc` は、展開したパッケージの `bin/domainc` に PATH を通したもの）:

```sh
domainc verify
domainc generate --out app/generated/default
domainc generate --backend verified --out app/generated/verified
tsc -p app/tsconfig.json
node app/dist/test/app.test.js
```

CI では `scripts/user-smoke.sh` が、ビルドしたパッケージを一時ディレクトリに展開し、このディレクトリのコピーで同じ手順（Go / Rust の生成、testgen、`graph --abstract` を含む）を実行します。リポジトリのパスは使いません（例外は、テスト用に固定した `tsc` だけです）。

## Go と Rust のアプリ（#166）
同じワークフローを、生成した Go / Rust の façade（ADR-0040）で書いたアプリです。どちらも外部依存はありません（Go は標準ライブラリだけ、Rust は `rustc` と std だけ）。

- `../goapp/`: `store.go`（イベントストア）、`service.go`（replay → Decide → 追記）
  - テスト: シナリオ、ランダムウォーク、fixture との照合（`DecodeState` / `DecodeCommand` → `Decide` → `EncodeEvent`）
  - `cmd/trace`: 3 言語の比較用の出力
- `../rsapp/`: `store.rs`、`main.rs`（テスト。`./app trace` で比較用の出力）

```sh
domainc generate --target go   --out goapp/approval
domainc generate --target rust --out rsapp/gen
domainc testgen --out fixtures
(cd goapp && go test ./...)
(cd rsapp && rustc --edition 2021 -D warnings -o app main.rs && ./app)
```

`app/test/trace.ts`、`goapp/cmd/trace`、`rsapp`（`trace`）は、同じ乱数（mulberry32）と同じコマンドの形で 200 本 × 40 ステップを実行します。各ステップの判定と最終状態をワイヤ形式の JSON で出力するので、user smoke で 3 つが一致することを確かめます。
