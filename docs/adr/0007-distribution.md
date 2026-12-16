# ADR-0007: 配布方式（暫定）

- 状態: 一部 Accepted（ローカルのパッケージ化・チェックサム・SBOM）。署名と配布チャネルは Proposed（所有者の判断待ち）
- 日付: 2026-12-16

## 現状（P0/P1）
ソースからのビルドのみ: `cd compiler && lake build` と `go build ./cmd/domainc`。Go バイナリ単体では動作せず、ビルド済み Lean worker と、その toolchain（elan 経由の Lean 4.24.0）が必要。

## 候補（P5 / Issue D15 で決定）
GoReleaser による CLI 配布、Lean worker のプラットフォーム別配布、checksum、SBOM、署名。Linux/macOS を優先し、Windows は検証できた場合のみ対応表に追加。

## 決定（P5 / D15）
- `scripts/package.sh` は、現在のプラットフォーム向けに別の場所へ展開できるアーカイブを作る（worker は Lean のランタイムを静的リンクしている。依存はシステムライブラリだけ）。`.sha256` と CycloneDX の SBOM を作る。
- `scripts/install-smoke.sh` は、チェックサムを照合して一時ディレクトリに展開し、リポジトリのパスを使わずに `init`→`doctor`→`check`→`verify`→`generate`→`testgen`→`explore` を実行する。生成したコードで fixture も実行する。check.sh（CI の ubuntu/macOS）で実行する。
- 古いビルドの検出は、Lake のトレースに記録されたパスを末尾で照合するので、展開先でも機能する。
- 対応表: macOS arm64 / Linux x86_64。Windows は未検証なので載せない（docs/distribution.md）。
- **署名・リリースの公開・配布チャネルは実施しない**（ゴールの制約と所有者の判断待ち）。
