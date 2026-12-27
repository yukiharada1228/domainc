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
アーカイブの中身: `bin/domainc`、`compiler/`（worker、DomainC のライブラリのすべてのモジュールの `.olean`、検証用のソース）、`examples/`、`sbom.cdx.json`（CycloneDX 1.5）、`LICENSE`、`SECURITY.md`、`docs/`。実行には、`compiler/lean-toolchain` が指定する Lean toolchain（elan で取得）が必要です。Go のバイナリだけでは動作しません。

### checksum（#264）
`scripts/package.sh` は、アーカイブの横に `<アーカイブ名>.sha256`（`shasum -a 256` の形式）を作ります。`scripts/install-smoke.sh` は、展開する前に `shasum -a 256 -c` で照合し、合わなければ止まります。check.sh は、1 バイト足したアーカイブを照合が拒否することを確かめます。1 バイト足しても gzip は読めるので（tar は警告するだけ）、止めているのは照合です。checksum は配布の途中の破損を見つけるもので、改ざんした人がチェックサムも差し替える場合は防げません（署名は所有者の判断待ち）。

### ライブラリの .olean（#239）
利用者の仕様は、パッケージの中の DomainC のライブラリ（`DomainC.Model.DataDecider`、`DomainC.Model.DecideOk` など）を import します。`scripts/package.sh` は、worker と、lakefile のライブラリ `DomainC` の両方をビルドします。worker だけでは、ライブラリのすべてのモジュールはビルドされません（`DomainC`、`DomainC.Model.DecideOk`、`DomainC.IR.Show` は、ライブラリのルートからしか import されていません）。

パッケージを作った後、`scripts/package-check.sh` が、パッケージに入った DomainC のソース（`compiler/DomainC.lean` と `compiler/DomainC/**/*.lean`）それぞれに `.olean` があることを確かめます。欠けていれば、package.sh は失敗します。

`scripts/check.sh` は、ほかの Lean のビルドより先にパッケージを作ります。clean な実行（CI、`compiler/.lake/build` を消した後）では、パッケージは package.sh が自分でビルドしたものだけでできています。後の install smoke と user smoke は、このパッケージを使います。

## 未実施（所有者の判断待ち）
選択肢と推奨は [docs/security/d15-inventory.md](security/d15-inventory.md) にあります。
- 配布物の**署名**（鍵の管理と方式）
- **配布チャネル**（GitHub Releases、GoReleaser、パッケージマネージャ）と、リリース用 workflow の追加
- 公開のライセンス承認（ADR-0001）
