# 依存とライセンス（`scripts/license-check.sh` で検査）

| 依存 | 用途 | ライセンス | 同梱 |
|---|---|---|---|
| Go 標準ライブラリ | CLI | BSD-3-Clause | 静的リンク |
| Go モジュール依存 | — | なし（`go list -m all` が本体のみであることを検査） | — |
| Lean 4 v4.24.0 | worker のランタイム（静的リンク）、`.olean` | Apache-2.0（toolchain の `LICENSE` を検査） | ランタイムは静的リンク。コアライブラリは利用者の elan toolchain を使う |
| GNU MP（GMP） | Lean ランタイム経由で worker に**静的リンク** | LGPL-3.0-or-later OR GPL-2.0-or-later | 静的リンク。**LGPL の静的リンクに伴う義務（再リンク可能性の提供など）の扱いは所有者の判断待ち（#25）** |
| libuv | 同上 | MIT | 静的リンク |
| mimalloc | 同上 | MIT | 静的リンク |
| elan | toolchain の管理 | Apache-2.0 OR MIT | 同梱しない |
| TypeScript 5.9.3 | **テストのみ**（strict の型検査） | Apache-2.0（`package.json` を検査） | 同梱しない |
| 生成コード | — | 外部依存なし | — |

domainc 自体のライセンスは Apache-2.0（候補）。公開前に所有者の承認が必要（ADR-0001）。

パッケージには、Lean toolchain の第三者ライセンス表記を `THIRD_PARTY_LICENSES` として同梱する。`scripts/license-check.sh` は、worker のシンボル（`nm`）から静的リンクされたライブラリを検出し、SBOM に載っていなければ失敗する（独立レビュー B1）。
