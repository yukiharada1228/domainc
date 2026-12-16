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
アーカイブの中身: `bin/domainc`、`compiler/`（worker、`.olean`、検証用のソース）、`examples/`、`sbom.cdx.json`（CycloneDX 1.5）、`LICENSE`、`SECURITY.md`、`docs/`。実行には、`compiler/lean-toolchain` が指定する Lean toolchain（elan で取得）が必要です。Go のバイナリだけでは動作しません。

## 未実施（所有者の判断待ち）
- 配布物の**署名**（鍵の管理と方式）
- **配布チャネル**（GitHub Releases、GoReleaser、パッケージマネージャ）と、リリース用 workflow の追加
- 公開のライセンス承認（ADR-0001）
