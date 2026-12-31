# domainc

Lean 4 で業務ドメインを定義し、同じ仕様から**純粋関数の TypeScript**（Go・Rust・Python にも出力できます）・状態遷移図（Mermaid）を生成し、明示した不変条件・安全性を Lean で証明するコンパイラです。特定のアプリケーションフレームワークに依存せず、生成コードは外部ランタイム依存を持ちません。`--arch clean` で、生成した純粋関数をドメイン層とするクリーンアーキテクチャの構成（ユースケース・ポート・コントローラ・プレゼンタ）も TypeScript と Python で生成します（ADR-0047）。

> 状態: **P0/P1（有限状態の垂直スライス）**。計画書: [docs/implementation-plan.md](docs/implementation-plan.md)。設計判断: [docs/adr](docs/adr/README.md)。

## 構成
- `compiler/` — Lean 4（意味論・証明・公理監査・コード生成、`domainc-worker`）
- `cmd/domainc`, `internal/` — Go CLI（worker の起動・プロトコル検査・成果物の公開のみ）
- `examples/order/` — Order ドメイン
- `examples/subscription/` — サブスクリプション課金（データ付き Decider、イベントは variant、日割り返金、不変条件「返金総額 ≤ 課金総額」の証明、抽象化）と、生成コードを外部依存なしで使う利用側アプリ（`app/`）
- `examples/inventory/` — 在庫引当（コレクションを持つ集約）
- `examples/fulfillment/` — 在庫の引当と注文の承認をつなぐ Saga（補償の義務と駆動のモデルの証明、駆動する層の生成。ADR-0067）
- `examples/checkout/` — 在庫の引当と決済の仮押さえを同時に出す Saga と、参加する集約 Payment・Timer（結果を待つコマンドが 2 つ。期限はタイマーへの予約として出す。ADR-0067 の段階 4・5）
- `examples/booking/` — 会議室予約（プロジェクト側でのドメイン登録。ADR-0033）
- `examples/approval/` — 承認ワークフロー（パッケージを展開した domainc だけで書いた利用者のプロジェクト）
- `examples/order-saga/` — 注文の Saga（在庫・決済・出荷にまたがる手順の進行役を Decider として書き、補償の正しさと返事の重複への耐性を証明。イベントストアを Outbox として読む中継の例つき。ADR-0066）
- `protocol/v1.schema.json` — worker プロトコル（正本）

Go バイナリだけでは動作しません。ビルド済みの Lean worker が必要です。

## 必要なもの
Go バイナリだけでは動作しません。ビルド済みの Lean worker と、固定した Lean toolchain が必要です。ドメインのエントリポイントは、自分のプロジェクトの `domainc.toml` の `[[domain]]` で登録できます（`[trust] run_project_lean = true` による明示的な許可が必要。ADR-0033）。組み込みのドメインは `compiler/Registry.lean` に登録されています。

- [elan](https://github.com/leanprover/elan)（`compiler/lean-toolchain` の Lean 4.24.0 を使用）
- Go 1.26
- GMP のビルド用（`scripts/gmp-build.sh`。ADR-0061）: C コンパイラ、`make`、`m4`、`curl`、`xz`
- テストのみ: Node.js 24 系と npm（TypeScript 5.9.3 を `tests/ts` に固定）、Rust（`rustc`）、Python 3.9 以降（`python3`。外部パッケージは不要）

## クイックスタート
リポジトリのルートで実行します（`scripts/readme-smoke.sh` が CI でこのブロックをそのまま実行します）。
<!-- quickstart:begin -->
```sh
scripts/gmp-build.sh
(cd compiler && lake build)
go build -o bin/domainc ./cmd/domainc
rm -rf demo && mkdir demo && cd demo
../bin/domainc init --entry Domain.Account
../bin/domainc doctor
../bin/domainc check
../bin/domainc verify
../bin/domainc generate --out generated
../bin/domainc testgen
../bin/domainc explore --entry Domain.Expense --max-states 1000
../bin/domainc generate --entry Domain.Expense --out generated-expense
../bin/domainc generate --entry Domain.Bank --backend verified --out generated-bank
```
<!-- quickstart:end -->
`--compiler-dir` は不要です。CLI は、実行ファイルの実体から見た `../compiler` を探します（ADR-0039）。この探し方は、リポジトリ内の `bin/domainc` でも、`scripts/package.sh` のパッケージを展開した場所でも同じです。`PATH` 上のシンボリックリンクから起動しても見つかります。
`demo/generated/account.ts` は依存のない純粋関数の TypeScript、`domainc-manifest.json` は証明義務ごとの状態と検証ステータス（`model` 以外は `not_verified`）、`demo/fixtures/` は Lean の参照意味論から作った fixture です。`--backend verified` で生成した `generated-bank` は、lowering の翻訳検証と `compile_correct` が通ると `ir=verified backend=verified` になります（`emission` は常に `not_verified`）。

## インストールしたパッケージで始める
`scripts/package.sh` が作るパッケージ（`domainc-<version>-<os>-<arch>.tar.gz`）を展開した場合の手順です。Go は不要です。Lean の固定バージョン（`compiler/lean-toolchain`）を elan で入れておきます。

```sh
tar -xzf domainc-0.2.0-darwin-arm64.tar.gz -C ~/opt
ln -s ~/opt/domainc-0.2.0-darwin-arm64/bin/domainc ~/bin/domainc   # PATH 上のどこでもよい
mkdir my-domain && cd my-domain
domainc init            # domainc.toml を作る。コンパイラの場所は書かなくてよい（ADR-0039）
domainc doctor          # どの worker を使うかを表示する
```

続けて、自分のドメインを Lean で書き（`spec/MyDomain.lean`）、`domainc.toml` に `[trust] run_project_lean = true` と `[[domain]]` を書きます。手順は [docs/guide.md](docs/guide.md)、動く例はパッケージの中の `examples/booking/`（`spec/` と `domainc.toml`）にあります。

```sh
domainc verify   --entry MyDomain
domainc generate --entry MyDomain --out generated
domainc generate --entry MyDomain --backend verified --out generated-verified
domainc testgen  --entry MyDomain
```

生成 TS は、アプリからそのまま呼べる API も公開します（ADR-0032）。

```ts
import { decide, replay, type Account, type Command } from "./generated/bank";
const s: Account = replay([]);
const r = decide(s, { kind: "deposit", amount: 10n } as Command); // Result<ReadonlyArray<Event>, …>
```

レコードと enum は `export type`（Lean 名の最後の成分）、関数は Lean の引数名を使った位置引数になります。`Domain_Bank_decide(arg)` と `decode_…` / `encode_…` は JSON 境界用のワイヤ形式です。façade は印字だけで意味を持たないため、`emission` と同じく `not_verified` です。

## クリーンアーキテクチャの構成で生成する
データ付き Decider（`decide` と `replay`）からは、アプリの骨組みごと生成できます（TypeScript と Python。ADR-0047）。

```sh
domainc generate --entry Domain.Subscription --arch clean --out app
domainc generate --entry Domain.Subscription --arch clean --target python --out sub_app
```

`domain/`（生成した純粋関数）、`application/`（コマンドごとのユースケース、イベントストアのポート）、`adapters/`（コントローラ、プレゼンタ、メモリ上のイベントストア、SQLite のストア）、`main`（Composition Root）ができます。フレームワークやデータベースのドライバは含みません（SQLite のストアは、Python では標準ライブラリを使い、TypeScript では接続を受け取ります。ADR-0057）。Read Model（イベントの fold）とクエリを登録すると、Query 側（クエリのユースケース、Read Model のストアのポート、Projector、Read Model をコマンドから切り離して更新する Dispatcher）も生成します（CQRS。ADR-0048、ADR-0055）。生成する手順（版を条件とする追記、世代と position を条件とする Read Model の保存）は Lean でモデル化してあり、並行して実行しても、保存されるイベント列が正当な履歴であること、Read Model が壊れないことを証明しています（モデルについての証明です。ADR-0049）。自分で書いたストアのアダプタがモデルの前提を満たすかを検査する道具（`conformance/`）も生成します（ADR-0056）。壊れた Read Model は、イベントから作り直せます（`Projector.rebuild`。ADR-0058）。作り直しの前に読んだ処理が、あとから壊れた値を保存することはありません（Read Model の世代番号。ADR-0059）。詳しくは [docs/guide.md](docs/guide.md) の 6 章にあります。

## 実ドメインを書く
自分の業務ドメインを仕様にしてコードを生成し、アプリから使うまでの手順は [docs/guide.md](docs/guide.md) にあります（例: `examples/subscription/`）。不変条件の証明の定型は [docs/proof-recipe.md](docs/proof-recipe.md) にあります。

## コマンド
| コマンド | 内容 |
|---|---|
| `init` | `domainc.toml` を作成（既存のファイルは上書きしない） |
| `doctor` | toolchain の固定、`lean`/`lake`、worker、プロトコル、Lean のバージョンを点検 |
| `check` | ビルド済みの成果物の公理監査と lowering の検査（古いビルドは拒否） |
| `verify` | ソースを再エラボレートし、失敗した義務と未解決ゴールを報告（`--format sarif` で IDE・code scanning 向けの SARIF を出力） |
| `generate` | 検証ゲートを通ったエントリから TS・Mermaid を生成（`--backend verified` で、純粋関数を意味保存が証明済みのコンパイラで出力。`--target go|rust` で状態機械と純粋関数を Go/Rust に、`--target python` で純粋関数を Python に出力。`--arch clean` で、純粋関数をドメイン層とするクリーンアーキテクチャの構成を TypeScript / Python で出力） |
| `explore` | 有限の到達可能性。最短の反例、上限に達したら inconclusive |
| `testgen` | fixture（bigint は十進文字列、期待値は Lean の参照意味論）。`--runtime` で、実行規則のモデルのトレースも出力する（ADR-0050） |
| `version` | CLI・プロトコル・コンパイラのバージョン |

終了コード: 0 成功, 1 入力エラー, 2 証明失敗・反例, 3 未対応, 4 ツールチェーン/プロトコル, 5 探索不確定, 6 内部エラー。

## 検証
```sh
scripts/check.sh
```
Go unit テスト（fake worker）、Lean ビルド、公理監査セルフテスト、Lean 負例、tsc strict、Lean 評価と実 JS の 20 組差分テスト、golden、再生成バイト一致を実行します。

証明済み範囲と未証明事項: [docs/spec/verification-status.md](docs/spec/verification-status.md)。

## ライセンス
Apache-2.0（2026-12-17 に所有者が承認。ADR-0001）。パッケージに同梱する GMP は LGPL-3.0-or-later OR GPL-2.0-or-later で、worker から動的にリンクし、差し替えられます（`third_party/gmp/`、ADR-0061）。
