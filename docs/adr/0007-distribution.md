# ADR-0007: 配布方式（暫定）

- 状態: Proposed / 日付: 2026-12-16

## 現状（P0/P1）
ソースからのビルドのみ: `cd compiler && lake build` と `go build ./cmd/domainc`。Go バイナリ単体では動作せず、ビルド済み Lean worker と、その toolchain（elan 経由の Lean 4.24.0）が必要。

## 候補（P5 / Issue D15 で決定）
GoReleaser による CLI 配布、Lean worker のプラットフォーム別配布、checksum、SBOM、署名。Linux/macOS を優先し、Windows は検証できた場合のみ対応表に追加。
