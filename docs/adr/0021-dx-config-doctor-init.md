# ADR-0021: 設定ファイル・doctor・init（D14）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `domainc.toml`（計画書 §10 の提案形式）: `schema_version`、`[project] root/entry`、`[compiler] dir/verification`、`[output] target/dir`。Go 標準ライブラリに TOML パーサはなく、外部依存を増やさないため、**必要な部分集合だけを厳格に解釈**する独自パーサにした（文字列と整数だけ。未知のセクション・キー、重複は拒否する）。`verification` は `strict`、`target` は `typescript` だけを受け付ける（未実装の値を成功扱いしない）。
- 優先順位: コマンドラインのフラグ > `domainc.toml` > 環境変数 `DOMAINC_COMPILER_DIR` > 既定値。不正な設定ファイルは入力エラー（終了コード 1）。
- `domainc init`: `domainc.toml` を作成する。既存のファイルは上書きしない（`O_EXCL`）。エントリは `compiler/Registry.lean` に登録が必要で、プロジェクトの動的な読み込みは未対応だと明示する。
- `domainc doctor`: 何もインストールしない。toolchain の固定、`lean --version`（compiler ディレクトリで実行するので elan が固定版を選ぶ）、`lake --version`、worker の存在、プロトコルのハンドシェイク、worker が報告する Lean のバージョンと固定版の一致を点検する。どれか失敗したら終了コード 4。
- README のクイックスタートは `scripts/readme-smoke.sh` が**そのまま抽出して実行**する（check.sh、CI）。「クリーン環境で README の手順が成功する」ことを機械的に担保する。

## P4 独立レビューを受けた改訂
- `project.root` は `"."` だけを受け付ける（ほかの値は暗黙に無視せず、エラーにする）。整数は十進の正規形だけ（`+1`・`01` は拒否）、文字列のエスケープは `\"` と `\\` だけ、セクションの重複は拒否、コメントの除去はエスケープを考慮する。
- doctor は、固定版が空なら失敗にする。worker の鮮度はエントリごとに check/generate で検査する、と表示する。
