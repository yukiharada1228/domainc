# ADR-0003: Go は薄い CLI shell

- 状態: Accepted / 日付: 2026-12-16

## 決定
- Go CLI は worker の起動・プロトコル検査・成果物の検査と公開・終了コード変換のみを行う。業務意味論や証明判定を再実装しない。
- 唯一の例外は**防御的な拒否**: worker が `ok` を返しても `verification.model != "verified"` なら公開しない（判定を緩める方向には決して働かない）。
- **Cobra は採用しない**（計画書 §10 では「候補」）。P1 のコマンド数では標準 `flag` で十分で、外部依存ゼロを維持できる。コマンドが増え補完等が必要になった時点で再検討する。
- 起動は `exec.CommandContext` で直接実行し、シェルを経由しない。timeout・キャンセル・stdout/stderr 上限（既定 16MiB/1MiB）を持つ。
- Lean/Lake を暗黙にインストール・更新しない。worker が無ければ終了コード4で停止し、ビルド方法を表示する。
- worker の場所は `--compiler-dir` > `$DOMAINC_COMPILER_DIR` > `./compiler`。

## 帰結
Go バイナリだけで Lean が不要になるとは主張しない（README に明記）。
