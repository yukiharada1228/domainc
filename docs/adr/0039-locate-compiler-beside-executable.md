# ADR-0039: インストールした CLI が、隣のコンパイラを見つける

- 状態: Accepted（2026-12-20。所有者から、判断を委ねられた）
- 関連: #144、#143（利用レポート）、#25 / #6（配布。保留のまま）、ADR-0033

## 背景
`scripts/package.sh` が作るパッケージは、`bin/domainc` と `compiler/`（ビルド済みの worker と Lean ライブラリ）を並べて置く。ところが CLI がコンパイラを探す場所は、`--compiler-dir`、`domainc.toml` の `[compiler] dir`、`$DOMAINC_COMPILER_DIR`、`./compiler` だけだった。そのため、インストールしたあとも、利用者は毎回コンパイラの場所を指定する必要があった。3 回の実ドメイン検証で、最後に残った導入の障害がこれだった。

公開リリース、署名、配布チャネル、LGPL への対応（#25）は、所有者の決定（2026-12-17）で「配布するまで保留」になっている。この ADR では、それらには触れない。

## 決定
探す順序を次のとおりにする。
1. `--compiler-dir`、または `domainc.toml` の `[compiler] dir`
2. `$DOMAINC_COMPILER_DIR`
3. `./compiler`（`lean-toolchain` がある場合だけ）
4. 実行ファイルの実体（`os.Executable` を `EvalSymlinks` で解決したもの）から見た `../compiler`
5. どれも見つからない場合は、`./compiler` を挙げて `E_TOOLCHAIN`（従来どおりのエラー）

- 1 と 2 で明示した場所が誤っている場合は、エラーにする。黙ってほかの場所を使うことはしない。
- `domainc init` は、既定ではコンパイラの場所を `domainc.toml` に書かない。従来は相対パスの `compiler` を書いていたので、インストールした環境では誤った場所を指していた。`--compiler-dir` を渡した場合だけ書く。
- どの worker を使っているかは、`domainc doctor` の出力で確かめられる。

## 信頼境界
新しい信頼は増えない。4 で使うのは、実行中の `domainc` と同じパッケージに入っていたコンパイラで、CLI 本体と同じ信頼の単位になる。シンボリックリンクは解決するので、`PATH` に置いたリンクのディレクトリではなく、パッケージ内の `compiler/` が選ばれる。3 は従来からある探索先で、`lean-toolchain` がないディレクトリを選ばないように、条件を狭めた。

## 検証
- `internal/toolchain` の単体テスト: シンボリックリンク経由の起動、`./compiler` の優先、明示した誤った場所でのエラー、何も見つからない場合のエラー。
- `scripts/install-smoke.sh`: `--compiler-dir` を指定せずに、`PATH` 上のシンボリックリンクから `init` → `doctor` → `verify` → `generate` → fixture までを実行する。
