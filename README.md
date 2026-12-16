# domainc

Lean 4 で業務ドメインを定義し、同じ仕様から**純粋関数の TypeScript**・状態遷移図（Mermaid）を生成し、明示した不変条件・安全性を Lean で証明するコンパイラです。特定のアプリケーションフレームワークに依存せず、生成コードは外部ランタイム依存を持ちません。

> 状態: **P0/P1（有限状態の垂直スライス）**。計画書: [docs/implementation-plan.md](docs/implementation-plan.md)。設計判断: [docs/adr](docs/adr/README.md)。

## 構成
- `compiler/` — Lean 4（意味論・証明・公理監査・コード生成、`domainc-worker`）
- `cmd/domainc`, `internal/` — Go CLI（worker の起動・プロトコル検査・成果物の公開のみ）
- `examples/order/` — Order ドメイン
- `protocol/v1.schema.json` — worker プロトコル（正本）

Go バイナリだけでは動作しません。ビルド済みの Lean worker が必要です。

## 必要なもの
- [elan](https://github.com/leanprover/elan)（`compiler/lean-toolchain` の Lean 4.24.0 を使用）
- Go 1.26
- テストのみ: Node.js 24 系と npm（TypeScript 5.9.3 を `tests/ts` に固定）

## 使い方
```sh
(cd compiler && lake build)          # Lean worker と証明のビルド
go build -o bin/domainc ./cmd/domainc
bin/domainc version
bin/domainc check --entry Domain.Order
bin/domainc verify --entry Domain.Account   # ソースを再エラボレートし、失敗した義務と未解決ゴールを報告
bin/domainc generate --entry Domain.Order --target typescript --out generated
bin/domainc explore --entry Domain.Expense --max-states 1000   # 到達可能性（反例・inconclusive）
bin/domainc testgen --entry Domain.Account                     # fixtures/（期待値は Lean の参照意味論）
bin/domainc generate --entry Domain.Account --target typescript --out generated-account
```
`generated/` に `order.ts`・`order.mmd`・`domainc-manifest.json` が出力されます。manifest には証明義務ごとの状態と、`model=verified / ir,backend,emission=not_verified` が記録されます。

終了コード: 0 成功, 1 入力エラー, 2 証明失敗, 3 未対応, 4 ツールチェーン/プロトコル, 5 探索不確定, 6 内部エラー。

## 検証
```sh
scripts/check.sh
```
Go unit テスト（fake worker）、Lean ビルド、公理監査セルフテスト、Lean 負例、tsc strict、Lean 評価と実 JS の 20 組差分テスト、golden、再生成バイト一致を実行します。

証明済み範囲と未証明事項: [docs/spec/verification-status.md](docs/spec/verification-status.md)。

## ライセンス
Apache-2.0（候補。公開前に所有者の承認を得る — ADR-0001）。
