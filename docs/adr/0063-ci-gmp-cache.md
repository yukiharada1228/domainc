# ADR-0063: CI で GMP のビルド結果をキャッシュする

- 状態: Accepted
- 関連: ADR-0044（CI の runner 未割当）、ADR-0061（GMP の動的リンク）、#239（package は何もない状態から作る）、#307（GMP の再現できるビルド）、#312

## 背景
CI の macOS の job では、`scripts/gmp-build.sh`（GMP 6.3.0 のダウンロード・ビルド・`make check`）に約 3.5 分かかる（run 52440070635）。GMP の入力（版・tarball の SHA-256・ビルドの設定）は、ほとんど変わらない。#307 から、同じ入力・同じツールなら、ビルドする場所によらず同じ libgmp になる。

## 決定
- `.github/workflows/ci.yml`（#313 から `check.yml`）で、`actions/cache@v6` を使って `compiler/.lake/gmp`（gmp-build.sh の install 先）だけをキャッシュする。新しく使う外部の action はこれだけで、オーナーが許可した。
- キーには、OS・アーキテクチャ・C コンパイラの版（`cc --version` の 1 行目のハッシュ）・`scripts/gmp-build.sh`（GMP の版と tarball の SHA-256 を含む）と `scripts/gmp/glibc-compat.h` のハッシュを入れる。restore-keys は使わず、完全に一致したときだけ戻す。
- 戻した後も、gmp-build.sh は stamp（設定の文字列）と、ライブラリ・BUILD-INFO があることを確かめる。合わなければビルドし直す。

### キャッシュしないもの
- **`compiler/.lake/build`（lake のビルド結果）：** check.sh は、CI ではこれが空であることを前提にしている。package の段を最初に実行し、パッケージには package.sh が自分でビルドしたものだけが入ることを確かめている（#239、docs/check-stages.md の段 2）。キャッシュから戻すと、ライブラリのモジュールが足りないパッケージを見逃す恐れがあるので、戻さない。
- **Lean toolchain（elan）：** ダウンロードと展開は約 5 秒で、キャッシュしても得がない。
- **README quickstart の段：** クリーンな複製の中で GMP をビルドし直す（README の手順そのものを確かめる段なので、変えない）。
- **release.yml：** キャッシュを使わない。リリースの成果物は毎回 clean にビルドする。

## 信頼
キャッシュから戻した GMP を、信頼の根拠にしない。gmp-check（静的リンクでないこと、同梱した libgmp が読み込まれること、差し替えられること、BUILD-INFO の版と SHA-256）と license-check は、キャッシュの有無によらず毎回すべて実行する。

GitHub Actions のキャッシュは、ブランチごとに分かれている。PR の run は、自分のブランチと、ベースブランチ（develop）のキャッシュを読める。develop のキャッシュに書き込めるのは、develop への push で動いた run だけで、fork の PR からは書き込めない。

## 結果
- キャッシュが当たった run では、GMP のビルドの分（macOS で約 3.5 分）だけ job が短くなる。CI の時間は、PR #312 で前後を比べた。
- GMP の入力かコンパイラが変われば、キーが変わって、ビルドし直す。
