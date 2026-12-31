# scripts/check.sh の段と、その依存

`scripts/check.sh` の段を足す・並べ替えるときに、この表を見て更新してください（#244）。

段には 2 種類あります。
- **開発者向けのテスト:** リポジトリのビルド（`compiler/.lake/build`、`bin/domainc`）を使ってよい
- **利用者の環境の再現:** 利用者が手にするもの（パッケージ、README の手順だけでビルドしたもの）だけで動かす。リポジトリや前の段が作ったものに頼ると、利用者の環境で壊れる不具合を見逃す（#239、#245、#246）

再現の段がリポジトリから使ってよいのは、**テスト用の道具**（`tests/ts` の tsc、`tests/differential/fixture_runner.mjs`、`tests/ts/tsconfig.json`）だけです。確かめる対象（パッケージ、CLI、コンパイラのライブラリ、例のプロジェクト、生成コード）は、利用者が手にするものから取ります。

clean な実行（CI、または `compiler/.lake/build` を消した後）では、段は上から順に実行されます。

## 一覧

| # | 段 | 種類 | 作るもの | 読むもの・前の段に頼る箇所 | 判断 |
|---|---|---|---|---|---|
| 1 | go vet / go test | 開発者 | Go のビルドキャッシュ | Go のソース | 前の段なし |
| 2 | package（#239） | 再現の準備 | `dist/domainc-*.tar.gz`、`bin/domainc`、`compiler/.lake/build`（worker とライブラリ `DomainC` 全体）、`compiler/.lake/gmp`（GMP の共有ライブラリ。ADR-0061） | Lean と Go のソース、GMP の tarball（版と SHA-256 を固定） | ほかの Lean のビルドより先に実行するので、clean な実行では package.sh が自分でビルドしたものだけがパッケージに入る。`package-check.sh` が、DomainC のソースそれぞれの `.olean` を確かめる。`.olean` を 1 つ消したパッケージが拒否されることも、ここで確かめる。#291 から、`scripts/gmp-build.sh` が先に GMP を共有ライブラリとしてビルドし（`make check` を含む）、worker はそれに動的にリンクする。同じ tarball と設定のビルドは作り直さない（clean な実行では `compiler/.lake/gmp` も消す）。CI は `compiler/.lake/gmp` だけを、入力とコンパイラの版が完全に一致したときにキャッシュから戻す（ADR-0063）。`compiler/.lake/build` は戻さない。最初に `scripts/version-check.sh` で、版が 4 か所（`internal/cli/cli.go`、`compiler/lakefile.toml`、`compiler/DomainC/Protocol/V1.lean`、README のアーカイブ名）で同じことを確かめ、どれか 1 つを変えたコピーが拒否されることも確かめる |
| 3 | lean build | 開発者 | worker、自己テストの実行ファイル、テストの `.olean` | 段 2 のビルドを再利用する（`scripts/gmp-build.sh` は段 2 のビルドをそのまま使う） | パッケージは段 2 で作り終えているので、ここで作るテストの `.olean` はパッケージに入らない |
| 4 | module boundaries | 開発者 | なし | `compiler/DomainC/IR/*.lean` | ソースだけを見る |
| 5 | proof audit self-test | 開発者 | なし | 段 3 の `audit-selftest` | 段 3 がなければ、実行ファイルがなく失敗する（見逃しではない） |
| 6 | translation validation self-test | 開発者 | なし | 段 3 の `tv-selftest` | 同上。`--list` が空なら失敗する |
| 7 | no sorry/admit/native_decide | 開発者 | なし | 信頼側のソース | ソースだけを見る |
| 8 | domainc check（Domain.Order、Domain.Fulfillment、Domain.Checkout） | 開発者 | `bin/domainc`（作り直す） | リポジトリの `compiler/`（`DOMAINC_COMPILER_DIR`） | リポジトリのビルドを使うことが目的 |
| 9 | negative Lean tests | 開発者 | なし | リポジトリの `compiler/`（`lake env lean`） | `.olean` が欠けていれば「意図した理由」と違うエラーになり、失敗する（見逃しではない） |
| 10 | e2e | 開発者 | `tests/ts/node_modules`（`npm ci`）、一時ディレクトリ | リポジトリの `compiler/`、段 3 のビルド | リポジトリのビルドに対するテスト。`TestStaleBuildRefused` は `examples/order` を書き換えて戻すので、最後に単独で実行する（#216）。Python は `-B` で実行し、バイトコードのキャッシュを使わない（#254: 大きさの変わらない変異を、同じ秒のうちに書くと古い `.pyc` が使われ、変異を見逃していた）。ADR-0060 から、テストは `tests/e2e/durations.tsv` の所要時間に基づいてプロセスへ配る。配る前に `scripts/e2e-shards-test.sh` が、2・3・4 プロセスで、すべてのテストがちょうど 1 回ずつ配られ、重いテストどうしが別のプロセスに入ることを確かめる（テストを 1 つ足した・消した一覧でも）。終わったあと、プロセスごとと各テストの所要時間を出す。プロセスごとの時間切れの上限は、予想の所要時間の 3 倍・最低 600 秒（#316、ADR-0060 の追記）。生成した Python の層と単一モジュールの `mypy --strict`（`TestPythonLayersStrictTypes`・`TestPythonModulesStrictTypes`）は、`DOMAINC_MYPY`、なければ PATH の mypy を使う。なければ飛ばし、飛ばしたことを表示する。CI（`CI=true`）では mypy がなければ失敗する。CI は `tests/mypy-requirements.txt` の版を、専用の仮想環境に入れる |
| 11 | README quickstart | **再現** | 一時ディレクトリ（作業ツリーの tracked なファイルだけのコピー） | コピーの中で README の手順どおりにビルドする。リポジトリからは段 10 の tsc（道具）だけ | `compiler/.lake` と `node_modules` がないことを最初に確かめる。#291 から、README の手順に `scripts/gmp-build.sh` が入ったので、コピーの中で GMP もビルドする。#321 から、GMP の配布元に届かない curl を PATH に置いて実行する（`scripts/gmp-offline-test.sh --smoke`）。使うのは、本体のツリーにある tarball（SHA-256 を照合してビルドし直す）か、本体のビルドで、ネットワークは使わない（ADR-0063 の追記）。#245 から、DecideOk を import するプロジェクト側のドメイン（approval）の check と verified 生成も、README のビルドだけで確かめる |
| 12 | CI job classification | 開発者 | なし | 記録した入力（`scripts/testdata/ci-outcome`） | 前の段なし |
| 13 | licenses | 開発者 | なし | 段 10 の `tests/ts/node_modules/typescript`、段 2 のパッケージ（SBOM と worker） | #247 から、worker がなければ失敗する（以前は、静的リンクと SBOM の照合を黙って飛ばしていた）。#263 から、照合するのはパッケージ（段 2 のアーカイブを展開したもの）の SBOM と worker。GMP を消した SBOM を拒否することも確かめる。#278 から、domainc のライセンスが Apache-2.0 でない SBOM と、`LICENSE` がリポジトリと違うパッケージも拒否する。#293 から、`scripts/gmp-check.sh`（license-check が呼ぶ）が、GMP が動的リンクであること（worker が GMP の記号を定義しない、libgmp を必要とし `../../gmp/lib` を探す）、同梱した libgmp が実際に読み込まれること（ローダーのトレース）、libgmp がないと worker が起動せず、別の内容に差し替えると差し替えたものが読み込まれること、`third_party/gmp/` のライセンス文・NOTICE・BUILD-INFO（gmp-build.sh の版と SHA-256 に一致）、SBOM の GMP の項目（版、ライセンス、動的リンク、同梱したファイルの SHA-256、tarball）を確かめる。GMP を静的リンクした worker（audit-selftest で代用）、libgmp がない、別の libgmp が読み込まれる、libgmp が変わった、LGPL の文がない・別の文、NOTICE がない、BUILD-INFO にソースの URL がない・版が違う、SBOM が静的リンク・別のライセンス・別の版・tarball なし、の 13 通りを、それぞれ想定した検査の文で拒否することも確かめる |
| 14 | install smoke | **再現** | 一時ディレクトリ | 段 2 のパッケージ。リポジトリからは tsc・fixture runner・tsconfig（道具）だけ | 組み込みのドメインと、パッケージの中の例（booking）を使う。#264 から、1 バイト足したアーカイブを checksum の照合で拒否する（展開する前に止まる）ことも確かめる。`sha256sum` があれば、同じ `.sha256` をそれでも照合する（docs/distribution.md の Linux の手順。Linux では必須） |
| 15 | user smoke | **再現** | 一時ディレクトリ | 段 2 のパッケージ。リポジトリからは tsc（道具）だけ | #246 から、例のプロジェクト（approval、reservation）をパッケージの中からコピーする（以前はリポジトリからコピーしていた） |

## 残している依存と、その理由
- **再現の段（11、14、15）が、段 10 の `tests/ts/node_modules` の tsc を使う:** tsc は、生成コードの型を検査するテスト用の道具で、利用者のアプリの依存ではない（生成コードは依存なし）。段 10 より前に動かすと、tsc がなく失敗するだけで、見逃しにはならない
- **段 13 が、段 10 の `node_modules/typescript` を読む:** テストにだけ使う TypeScript のライセンスの確認。なければ失敗する
- **段 5・6・9・10 が、段 2・3 のビルドを使う:** 開発者向けのテストで、リポジトリのビルドを確かめることが目的。ビルドがなければ失敗する

## 段を足すときに確かめること
- その段は、開発者向けのテストか、利用者の環境の再現か
- 再現の段なら、確かめる対象を、パッケージや README の手順だけでビルドしたものから取っているか。リポジトリから取ってよいのは、テスト用の道具だけ
- 前の段が作ったものがなかったとき、その段は**失敗する**か、**黙って通る**か。黙って通るなら、その段を直す
