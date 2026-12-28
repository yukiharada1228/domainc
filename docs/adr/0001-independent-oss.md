# ADR-0001: 独立OSS・フレームワーク非依存

- 状態: Accepted（ライセンス Apache-2.0 も 2026-12-17 所有者承認）
- 日付: 2026-12-16

## 文脈
domainc は業務ドメインの仕様から純粋関数・型・図・テストを生成する。特定のアプリケーションフレームワーク（Koyuki等）に結合すると、生成物と仕様の再利用性が失われる。

## 決定
- domainc は独立したOSSとし、Koyukiその他のアプリケーションフレームワークに依存しない。生成コードもフレームワーク・外部ランタイムに依存しない（`import` なし）。
- Web API・ORM・DB・DI・UI・外部通信は非目標（計画書 §1）。
- ライセンスは Apache-2.0 を候補とする。リポジトリには既に Apache-2.0 の `LICENSE` があるが、**公開前に所有者の承認を得る**（計画書 §2）。

## 帰結
- E2E で生成TSに `import`/`require(` が含まれないことを検査する。

## 所有者決定（2026-12-17）
ライセンスは Apache-2.0 で承認。配布（署名・チャネル・GMP の LGPL 対応）は #25 で、配布時に改めて決める。

## 追記: ライセンスの一致の検査（#278）
- `LICENSE`（Apache License 2.0）、パッケージに入れる `LICENSE`、SBOM の `metadata.component.licenses`（`Apache-2.0` だけ）が一致することを `scripts/license-check.sh` で確かめる。check.sh は、MIT を付けた SBOM と、`LICENSE` を書き換えたパッケージを拒否することも確かめる
- README と docs/security/licenses.md に残っていた「候補」の記述を、承認済みに直した（D15 の棚卸し #262 でも判断待ちと誤って書いていた）
