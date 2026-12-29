# ADR-0010: ツールチェーンの固定

- 状態: Accepted / 日付: 2026-12-16

| ツール | 固定値 | 場所 |
|---|---|---|
| Lean 4 | `leanprover/lean4:v4.24.0` | `compiler/lean-toolchain` |
| Go | 1.26（go.mod `go 1.26`、検証は 1.26.4） | `go.mod` |
| TypeScript（テスト専用） | 5.9.3 | `tests/ts/package.json` + lockfile |
| Node（テスト専用） | 24 系 LTS（CI） | `.github/workflows/check.yml`（ci.yml・ci-macos.yml から呼ぶ） |

- 外部 Lean ライブラリ（Mathlib、LeanAction 等）は採用しない。標準ライブラリで P0/P1 が成立することを確認した。
- 未確認 API を仮定しない方針に従い、使用した Lean API（`Lean.CollectAxioms.collect`, `Lean.importModules`, `Lean.initSearchPath`, `Lean.findSysroot`, `Lean.Json`）はすべて v4.24.0 でコンパイルして確認済み。`List.inj_on_of_nodup_map` 等、存在しなかった API は使用しない。
- TypeScript は生成コードの依存ではなく、strict 型検査とテスト実行にのみ使う。
