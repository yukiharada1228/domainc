# 配布とインストール（P5）

## 対応表
| プラットフォーム | 状態 | 根拠 |
|---|---|---|
| macOS arm64 | 対応 | ローカル・CI（macos-latest）で package → install smoke |
| Linux x86_64 | 対応 | CI（ubuntu-latest）で package → install smoke |
| Windows | **未対応** | 検証していない（計画書 §14 P5: 検証できた場合のみ表に追加） |

## 作り方とインストール
```sh
scripts/package.sh                                  # dist/domainc-<ver>-<os>-<arch>.tar.gz (+ .sha256)
scripts/install-smoke.sh dist/domainc-*.tar.gz      # 別の場所に展開して doctor→生成→fixture まで実行
```
アーカイブの中身: `bin/domainc`、`compiler/`（worker、DomainC のライブラリのすべてのモジュールの `.olean`、検証用のソース、`compiler/.lake/gmp/lib/` の GMP の共有ライブラリ）、`third_party/gmp/`（GMP の `NOTICE.md`、`BUILD-INFO`、ライセンス文。ADR-0061）、`examples/`、`sbom.cdx.json`（CycloneDX 1.5）、`LICENSE`、`SECURITY.md`、`docs/`。実行には、`compiler/lean-toolchain` が指定する Lean toolchain（elan で取得）が必要です。Go のバイナリだけでは動作しません。

### checksum（#264）
`scripts/package.sh` は、アーカイブの横に `<アーカイブ名>.sha256`（`shasum -a 256` の形式）を作ります。`scripts/install-smoke.sh` は、展開する前に `shasum -a 256 -c` で照合し、合わなければ止まります。check.sh は、1 バイト足したアーカイブを照合が拒否することを確かめます。1 バイト足しても gzip は読めるので（tar は警告するだけ）、止めているのは照合です。checksum は配布の途中の破損を見つけるもので、改ざんした人がチェックサムも差し替える場合は防げません（署名は所有者の判断待ち）。

### ライブラリの .olean（#239）
利用者の仕様は、パッケージの中の DomainC のライブラリ（`DomainC.Model.DataDecider`、`DomainC.Model.DecideOk` など）を import します。`scripts/package.sh` は、worker と、lakefile のライブラリ `DomainC` の両方をビルドします。worker だけでは、ライブラリのすべてのモジュールはビルドされません（`DomainC`、`DomainC.Model.DecideOk`、`DomainC.IR.Show` は、ライブラリのルートからしか import されていません）。

パッケージを作った後、`scripts/package-check.sh` が、パッケージに入った DomainC のソース（`compiler/DomainC.lean` と `compiler/DomainC/**/*.lean`）それぞれに `.olean` があることを確かめます。欠けていれば、package.sh は失敗します。

`scripts/check.sh` は、ほかの Lean のビルドより先にパッケージを作ります。clean な実行（CI、`compiler/.lake/build` を消した後）では、パッケージは package.sh が自分でビルドしたものだけでできています。後の install smoke と user smoke は、このパッケージを使います。

## リリース（#279、ADR-0007）
配布チャネルは GitHub Releases です。`.github/workflows/release.yml` が、`v*` の tag で次を行います。
1. ubuntu-latest と macos-latest で `scripts/package.sh` を実行し、`scripts/license-check.sh` と `scripts/install-smoke.sh` で確かめる。tag は CLI の版（`internal/cli/cli.go` の `Version`）と同じ `v<版>` でなければ失敗する
2. アーカイブを GitHub artifact attestation（`actions/attest-build-provenance`）で attest する。長期の鍵は持たず、GitHub Actions の OIDC トークンで署名する
3. **下書き（draft）**の Release を作り、各プラットフォームのアーカイブ、`.sha256`、SBOM（`<アーカイブ名>.sbom.cdx.json`）を添付する

手動の実行（workflow_dispatch）は、1 のビルドと確認と、成果物のアップロード（workflow の artifact）だけを行います。attest も Release もしません。

### 所有者がリリースする手順
1. 版を上げた PR をマージする。版は `internal/cli/cli.go` の `Version`、`compiler/lakefile.toml`、`compiler/DomainC/Protocol/V1.lean` の `compilerVersion`、README のアーカイブ名の 4 か所にあり、`scripts/version-check.sh`（check の package の段）が同じことを確かめる
2. develop（または main）のそのコミットに `v<版>` の tag を打って push する（`git tag v0.1.0 && git push origin v0.1.0`）
3. release workflow が終わったら、Releases の下書きを開き、両プラットフォームのファイルがそろっていることと、attestation があること（`gh attestation verify` が通ること）を確かめてから公開する

### 利用者が確かめる手順
```sh
shasum -a 256 -c domainc-<版>-<os>-<arch>.tar.gz.sha256     # macOS
sha256sum -c domainc-<版>-<os>-<arch>.tar.gz.sha256         # Linux
gh attestation verify domainc-<版>-<os>-<arch>.tar.gz --repo yukiharada1228/domainc
```
最小構成の Linux（たとえば Docker の `ubuntu:24.04`）には `shasum` がありません（perl に含まれる）。`sha256sum`（coreutils）で同じファイルを照合できます。`scripts/install-smoke.sh` は、`sha256sum` があるときは両方で照合します。
`gh attestation verify` は、アーカイブがこのリポジトリの release workflow でビルドされたことを確かめます。チェックサムだけでは、チェックサムごと差し替えられた改ざんは防げません。

## GMP（LGPL）
worker は GMP を**動的に**リンクし、パッケージに共有ライブラリ（`compiler/.lake/gmp/lib/`）、ライセンス文、ソースの入手先と版（`third_party/gmp/`）を同梱する（ADR-0061、方針 B。2026-12-28 所有者承認）。利用者は、`third_party/gmp/NOTICE.md` の手順で libgmp を差し替えられる。`scripts/license-check.sh`（`scripts/gmp-check.sh`）が、動的リンク・同梱・差し替え・ライセンス文・SBOM をパッケージごとに確かめる。法的な確認はしていない（ADR-0061 の「不確かな点」）。

## 未実施
- パッケージマネージャ（Homebrew など）での配布
