# D15（配布・セキュリティ・文書）の棚卸し

#25 の受け入れ条件を項目に分け、どこまでできているかを確かめた結果です（epic #262）。「済み」は、根拠を実際に確かめた項目だけです。check.sh の段や negative test で、失敗を検出できることまで見ています。

## 一覧
2026-12-28 に所有者が判断した項目を反映した（epic #276）。

| 項目 | 状態 | 根拠 |
|---|---|---|
| リリース成果物の作り方 | 済み | `.github/workflows/release.yml`（#279、PR #284）が、package.sh を ubuntu-latest と macos-latest で動かし、license-check と install-smoke で確かめる。workflow_dispatch の実行（run 52235276552）で、両 OS の成果物ができ、名前・`.sha256`・SBOM が package.sh の出力と同じことを確かめた |
| checksum の生成と検証 | 済み | package.sh が `.tar.gz.sha256` を作り、install-smoke が展開の前に照合する。check.sh は、1 バイト足したアーカイブを照合で拒否することを確かめる（#264、PR #270）。release の job も添付の前に照合する |
| SBOM | 済み | パッケージに CycloneDX 1.5 の `sbom.cdx.json`。license-check がパッケージの worker と版に照らして検査し、check.sh は GMP を消した SBOM を拒否することを確かめる（#263、PR #269）。Release には `<アーカイブ名>.sbom.cdx.json` として添付する（#279） |
| 署名 | 済み（tag のとき） | GitHub artifact attestation（`actions/attest-build-provenance@v4`、長期の鍵なし）。tag のときだけ動く。tag はまだ打っていないので、attestation の実物はまだない。利用者は `gh attestation verify` で確かめる（docs/distribution.md） |
| 依存ライセンスの確認 | 済み（検査）／**判断待ち**（GMP） | license-check が、Go の依存なし・Lean・TypeScript（テストのみ）・静的リンクされたライブラリと、domainc の Apache-2.0（LICENSE・パッケージ・SBOM の一致）を検査する（#247、#263、#278、PR #281）。MIT を付けた SBOM と LICENSE を変えたパッケージを拒否することを確かめる。GMP（LGPL）の義務は判断待ち |
| domainc のライセンス | 済み | Apache-2.0（ADR-0001、2026-12-17 承認）。前の版のこの表は、誤って判断待ちとしていた |
| 信頼境界の文書 | 済み | `docs/security/trust-boundary.md`（#265、PR #271、署名と release workflow を #279 で追記） |
| セキュリティ文書（報告窓口） | 済み（文書）／**所有者の操作待ち**（設定） | SECURITY.md に、窓口（Private vulnerability reporting）と対応する版（最新のリリースだけ）を書いた（#277、PR #283）。リポジトリの設定ではこの機能がまだ無効（2026-12-28、`gh api .../private-vulnerability-reporting` が `enabled:false`） |
| 公開 | **所有者の操作待ち** | tag を打つことと、draft の Release を公開することは所有者が行う（docs/distribution.md の手順） |

## 所有者が行うこと
1. Private vulnerability reporting を有効にする（Settings → Security の「Private vulnerability reporting」で Enable）
2. リリースするときは、`v<版>` の tag を打ち、release workflow が作った draft を確かめてから公開する（docs/distribution.md）

## 所有者の判断が要る項目（残り）
| 決めること | 選択肢 | 推奨 | 決めた後の作業 |
|---|---|---|---|
| GMP（LGPL）の静的リンク | (a) LGPL の義務（再リンクできる形の提供など）を果たす (b) GPL-2.0-or-later を選ぶ (c) GMP を使わない Lean のビルド、または動的リンクに変える | 法務の確認が要る。技術的に最も簡単なのは (a) の一部として、worker のオブジェクトファイルとリンクの手順を配ること | 選んだ方式によって小〜大。ADR |

## 決まった項目（2026-12-28）
| 決めたこと | 決定 | PR |
|---|---|---|
| リリース用のツール | package.sh を Actions の matrix で動かし、draft の Release に添付する（GoReleaser は使わない） | #284 |
| 署名の方式 | GitHub artifact attestation | #284 |
| 配布チャネル | GitHub Releases | #284 |
| 報告窓口 | Private vulnerability reporting | #283 |
| 対応する版 | 最新のリリースだけ | #283 |
| ライセンス | Apache-2.0（2026-12-17 承認済み。文書と検査を合わせた） | #281 |

## 確かめ方
- checksum: check.sh の「install smoke」の段（`install smoke refuses a changed archive`）
- SBOM と依存: check.sh の「licenses」の段（`license-check rejects an SBOM without GMP`、`... another license`、`... whose LICENSE differs`）
- リリース: release workflow の workflow_dispatch の実行（https://github.com/yukiharada1228/domainc/actions/runs/52235276552）
- 文書: docs/security/trust-boundary.md、SECURITY.md、docs/security/licenses.md
