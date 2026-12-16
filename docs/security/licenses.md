# 依存とライセンス（`scripts/license-check.sh` で検査）

| 依存 | 用途 | ライセンス | 同梱 |
|---|---|---|---|
| Go 標準ライブラリ | CLI | BSD-3-Clause | 静的リンク |
| Go モジュール依存 | — | なし（`go list -m all` が本体のみであることを検査） | — |
| Lean 4 v4.24.0 | worker のランタイム（静的リンク）、`.olean` | Apache-2.0（toolchain の `LICENSE` を検査） | ランタイムは静的リンク。コアライブラリは利用者の elan toolchain を使う |
| elan | toolchain の管理 | Apache-2.0 OR MIT | 同梱しない |
| TypeScript 5.9.3 | **テストのみ**（strict の型検査） | Apache-2.0（`package.json` を検査） | 同梱しない |
| 生成コード | — | 外部依存なし | — |

domainc 自体のライセンスは Apache-2.0（候補）。公開前に所有者の承認が必要（ADR-0001）。
