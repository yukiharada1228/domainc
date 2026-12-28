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

domainc 自体のライセンスは Apache-2.0（2026-12-17 に所有者が承認。ADR-0001）。`scripts/license-check.sh` は、リポジトリの `LICENSE` が Apache License 2.0 であること、パッケージの `LICENSE` がそれと同じであること、SBOM が domainc に Apache-2.0 だけを付けていることを確かめる（#278）。

パッケージには、Lean toolchain の第三者ライセンス表記を `THIRD_PARTY_LICENSES` として同梱する。`scripts/license-check.sh` は、パッケージの中の worker のシンボル（`nm`）から静的リンクされたライブラリを検出し、パッケージの中の `sbom.cdx.json` に（ライセンス付きで）載っていなければ失敗する（独立レビュー B1）。

### SBOM の検査（#263）
`scripts/license-check.sh <パッケージのディレクトリ>` は、パッケージに入った `sbom.cdx.json` を JSON として読み、次を確かめる。check.sh は、アーカイブを展開したものに対して実行する。
- CycloneDX 1.5 であること
- `metadata.component` が domainc で、版が CLI の版と一致すること
- lean4 の版が `compiler/lean-toolchain` と、Go 標準ライブラリの版が `go env GOVERSION` と一致し、ライセンスがあること
- worker に静的リンクされたライブラリ（GMP、libuv、mimalloc）が、ライセンス付きで載っていること

以前の照合は働いていなかった。`set -o pipefail` の下で `nm | grep -q` を条件にしていたので、grep が先に終わると nm が SIGPIPE で落ち、条件がいつも偽になっていた。照合先も package.sh の文面で、コメントにも一致した。check.sh は、GMP を消した SBOM を license-check が拒否することを確かめる。
