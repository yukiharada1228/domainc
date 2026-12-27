# D15（配布・セキュリティ・文書）の棚卸し

#25 の受け入れ条件を項目に分け、どこまでできているかを確かめた結果です（epic #262）。「済み」は、根拠を実際に確かめた項目だけです。check.sh の段や negative test で、失敗を検出できることまで見ています。

## 一覧
| 項目 | 状態 | 根拠 |
|---|---|---|
| リリース成果物の作り方 | 一部済み／**判断待ち** | `scripts/package.sh` が、現在のプラットフォーム（macOS arm64、Linux x86_64）向けに別の場所へ展開できるアーカイブを作る。check.sh が CI の両 OS で作り、install smoke と user smoke で使う（ADR-0007、#239）。リリース用のツールと workflow は入れていない |
| checksum の生成と検証 | 済み | package.sh が `.tar.gz.sha256` を作り、install-smoke が展開の前に `shasum -a 256 -c` で照合する。check.sh は、1 バイト足したアーカイブ（gzip としては読める）を照合で拒否することを確かめる（#264、PR #270） |
| SBOM | 済み | パッケージに CycloneDX 1.5 の `sbom.cdx.json`。`scripts/license-check.sh` が、パッケージの worker と版に照らして検査する。check.sh は、GMP を消した SBOM を拒否することを確かめる（#263、PR #269）。以前の照合は、`pipefail` と SIGPIPE のために一度も働いていなかった |
| 署名 | **判断待ち** | 未実装（ADR-0007 Proposed） |
| 依存ライセンスの確認 | 済み（検査）／**判断待ち**（義務と承認） | license-check が、Go の依存なし・Lean の Apache-2.0・TypeScript（テストのみ）・静的リンクされたライブラリを検査する（docs/security/licenses.md、#247、#263）。GMP（LGPL）の静的リンクに伴う義務と、domainc 自体のライセンスの承認（ADR-0001）は判断待ち |
| 信頼境界の文書 | 済み | `docs/security/trust-boundary.md` を現状に合わせた（#265、PR #271）。manifest の 4 項目、Go・Rust・Python の出力と façade と `--arch clean` の層が `not_verified` であること、検証キャッシュ、配布物、ci-runner の権限 |
| セキュリティ文書（報告窓口） | 下書き済み／**判断待ち**（窓口） | `SECURITY.md` に、対象範囲・脆弱性として扱うもの／扱わないもの・報告に書くこと（#266、PR #273）。窓口と対応する版の方針は未設定 |
| 公開 | **判断待ち** | 公開リリース・パッケージ公開はしていない |

## 所有者の判断が要る項目
| 決めること | 選択肢 | 推奨 | 決めた後の作業 |
|---|---|---|---|
| リリース用のツール | (a) GoReleaser を入れる (b) 今の package.sh を GitHub Actions の matrix で動かし、成果物を Release に添付する | (b)。成果物は Go のバイナリだけでなく、Lean の worker と `.olean` を含むので、GoReleaser の得意な形に合わない。package.sh と install smoke はすでに両 OS で動いている | release 用の workflow（tag で起動、`contents: write`）、ADR。中程度（PR 1〜2 本） |
| 署名の方式 | (a) Sigstore cosign の keyless（GitHub の OIDC。鍵の保管が要らない） (b) GPG の鍵 (c) GitHub の artifact attestation（`actions/attest-build-provenance`） (d) 署名しない | (c) または (a)。どちらも長期の秘密鍵を持たずに済む。(c) は追加のツールが要らず、`gh attestation verify` で利用者が確かめられる | workflow に `id-token: write` と `attestations: write` を足す、検証手順を docs に書く、ADR。小〜中程度 |
| 配布チャネルと公開の時期 | GitHub Releases、Homebrew tap、なし | まず GitHub Releases だけ。公開は、ライセンスの承認と報告窓口が決まってから | 上の release workflow に含まれる |
| 報告窓口 | (a) GitHub の Private vulnerability reporting (b) 専用のメールアドレス | (a)。リポジトリの設定だけで使え、個人のアドレスを出さない | リポジトリの設定を有効にし、SECURITY.md の「未設定」を書き換える。小 |
| 対応する版の方針 | 最新版だけ、直近の 2 つの minor など | 公開直後は最新版だけ | SECURITY.md の 1 節。小 |
| GMP（LGPL）の静的リンク | (a) LGPL の義務（再リンクできる形の提供など）を果たす (b) GPL-2.0-or-later を選ぶ (c) GMP を使わない Lean のビルド、または動的リンクに変える | 法務の確認が要る。技術的に最も簡単なのは (a) の一部として、worker のオブジェクトファイルとリンクの手順を配ること | 選んだ方式によって小〜大。ADR |
| domainc のライセンスの承認 | Apache-2.0（候補）など | Apache-2.0（ADR-0001 の候補のまま） | LICENSE と SBOM の確認。小 |

## 確かめ方
- checksum: check.sh の「install smoke」の段（`install smoke refuses a changed archive`）
- SBOM と依存: check.sh の「licenses」の段（`license-check rejects an SBOM without GMP`）
- 文書: docs/security/trust-boundary.md、SECURITY.md、docs/security/licenses.md
