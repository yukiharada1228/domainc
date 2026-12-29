# ADR-0061: GMP を動的リンクにして、共有ライブラリをパッケージに同梱する

- 状態: Accepted（方針 B はオーナー承認済み。2026-12-28）
- 関連: #289（epic）、#290（この ADR）、#25（D15）、#6（P5）、ADR-0001（ライセンス）、ADR-0007（配布）

## 背景
`domainc-worker` は Lean で書かれ、Lean の runtime を通して GNU MP（GMP）を**静的に**リンクしていた。GMP のライセンスは `LGPL-3.0-or-later OR GPL-2.0-or-later` である。LGPL のもとで、GMP を含むバイナリを配布する者が守る条件は、次の 3 つである。

1. GMP を使っていることを示し、ライセンス文を添える。
2. GMP のソースを入手できるようにする。
3. 利用者が GMP を差し替えられるようにする（静的リンクなら、再リンクできるオブジェクトファイルを配る）。

オーナーは、商用でも配布できる状態を求め、比べた 3 つの方針のうち **B（動的リンクにして共有ライブラリを同梱する）** を承認した。A（静的リンクのままオブジェクトファイルを配る）は再リンクできる状態を版ごとに保つのが重く、C（GMP を使わない）は Lean の toolchain を変える必要がある。

この ADR は法的助言に基づく判断ではない。条件の解釈に不確かな点があれば、PR に書き残してオーナーに伝える。

## 調べた結果（lean-toolchain: `leanprover/lean4:v4.24.0`）
- toolchain に入っている GMP は**静的ライブラリ `libgmp.a` だけ**で、共有ライブラリはない。版は 6.3.0。
- `leanc` は最後に `-lgmp` を渡す。`-L` を足すだけでは、Linux では toolchain の `libgmp.a` が先に選ばれ、静的リンクのままになる。**共有ライブラリのファイルを直接リンクに渡す**と、そちらで未定義の記号が解決され、`libgmp.a` は使われない（macOS・Linux とも確認した）。
- Linux の Lean は、古い glibc（2.27）の sysroot でリンクする。Ubuntu 24.04（glibc 2.39）でそのまま GMP をビルドすると、`__isoc23_strtol@GLIBC_2.38` を参照し、リンクできない。GMP をビルドするときに小さなヘッダ（`-include glibc-compat.h`。`__GLIBC_USE_C2X_STRTOL`〔glibc 2.38〜2.39〕と `__GLIBC_USE_C23_STRTOL`〔2.40 以降〕を 0 にする）を読み込ませると、`strtol`・`sscanf`・`fscanf` が C23 版（`__isoc23_*`）に置き換わらず、要求する glibc は 2.17 までに収まり、`make check` も通る（Ubuntu 22.04・24.04・25.10 で確認）。GMP のソースは変えない。C23 版との違いは `0b` の接頭辞を読むかどうかだけで、影響するのは GMP 自身の scanf 系の関数（`gmp_scanf` など）を呼ぶプログラムだけである。Lean の runtime はそれらを呼ばない。
- GMP 6.3.0 の configure の試験プログラムは C23 として正しくない。GCC 15（既定が C23。CI の ubuntu-latest の runner の `cc`）では「could not find a working compiler」で止まる。GMP は `-std=gnu17` でコンパイルする（すべての OS で）。
- macOS は、システムの clang でビルドした `libgmp.10.dylib` の install name を `@rpath/libgmp.10.dylib` にすれば、worker から読み込める。
- いずれも、利用者の環境には **Lean の toolchain がこれまでどおり必要**（elan で入れる。同梱しない）。toolchain の `lean` 自身に入っている GMP は、利用者が自分で入れたものであり、domainc の配布物ではない。

## 決定
### 入手元と版
- GMP **6.3.0**（Lean が使っている版と同じ）の公式 tarball `gmp-6.3.0.tar.xz` を使う。
  - 入手元: `https://gmplib.org/download/gmp/` を先に試し、失敗したら `https://ftp.gnu.org/gnu/gmp/` を使う。
  - SHA-256: `a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898`（2 つの入手元で一致を確認）。一致しなければビルドを止める。
- 新しいツールは入れない。`curl`、`tar`、`xz`、`m4`、`make`、C コンパイラ（CI の runner と開発環境に既にあるもの）だけを使う。OS のパッケージの libgmp は使わない（版と glibc の前提を固定できないため）。

### ビルド
- `scripts/gmp-build.sh` が、tarball の取得・検証・ビルド・`make check` を行い、`compiler/.lake/gmp/` に入れる。
  - 汎用の CPU 向けにする（`--host` / `--build` に `configfsf.guess` の結果を渡す。ビルドした機械の CPU に合わせ込まない）。
  - `--enable-shared --disable-static`。
  - C コンパイラに `-std=gnu17` を付ける。
  - Linux は `glibc-compat.h` を読み込ませる。macOS は install name を `@rpath/libgmp.10.dylib` にする。
  - tarball のチェックサムとビルドの設定が同じなら、作り直さない。clean なビルドでは `compiler/.lake/gmp/` も消す。
- `domainc-worker` だけを、共有ライブラリへリンクする（配布するのは worker だけで、テスト用の実行ファイルは配らない）。実行時の探索パスは、worker から見た `../../gmp/lib`（macOS は `@executable_path/../../gmp/lib`、Linux は `$ORIGIN/../../gmp/lib`）とする。開発時の `compiler/.lake/build/bin/` と、パッケージの中の同じ位置のどちらでも、同じ設定で読み込める。
- 共有ライブラリがなければ、worker のリンクは失敗する（黙って静的リンクに戻らない）。そのため、`lake build` の前に `scripts/gmp-build.sh` を実行する。

### パッケージ（利用者に公開する中身の変更）
- `compiler/.lake/gmp/lib/` に libgmp の共有ライブラリを入れる（Linux: `libgmp.so.10`、macOS: `libgmp.10.dylib`）。
- GMP のライセンス文（`COPYING.LESSERv3`、`COPYINGv3`、`COPYINGv2`）と、版・入手元・SHA-256・ビルドの設定・差し替えの手順を書いた文書を同梱する。
- SBOM の GMP の項目に、版、ライセンス、リンクの方法（動的、同梱）を書く。

### 検証
`scripts/license-check.sh` と `scripts/check.sh` で、次を機械的に確かめる。それぞれ、満たさない入力で失敗することも負のテストで確かめる。
- worker に GMP の記号が**定義されていない**（静的に入っていない）。
- worker が libgmp を必要とし（macOS は `otool -L`、Linux は `readelf -d`）、同梱した libgmp が読み込まれる。
- 同梱した libgmp を別の libgmp に差し替えると、差し替えたものが読み込まれる。
- ライセンス文とソースの入手先がある。
- SBOM の GMP の項目が上のとおりである。

## 結果
- 3 つの条件を、それぞれ同梱物と検査で満たす。差し替えは、`compiler/.lake/gmp/lib/` のファイルを置き換えるだけでできる。
- パッケージの中身と、開発時の手順（`lake build` の前に `scripts/gmp-build.sh`）が変わる。
- clean なビルドと CI の時間は、GMP のビルドと `make check` の分だけ延びる。
- libuv と mimalloc（MIT）は、これまでどおり静的リンクのままとする。
- 不確かな点: LGPLv3 の「Installation Information」の条件は、User Product（消費者向けの機器）に組み込む場合のもので、この CLI の配布には当たらないと判断した。法的な確認はしていない。

## 実装の記録
- #291: `scripts/gmp-build.sh`、`scripts/gmp/glibc-compat.h`、`compiler/lakefile.toml`（domainc-worker の `moreLinkArgs`）、`scripts/package.sh`（libgmp を `compiler/.lake/gmp/lib/` に同梱）、`scripts/check.sh`、README のクイックスタート。CI の ubuntu-latest（GCC 15）と macOS で、GMP のビルドと `make check`、worker のリンクが通った。
- #292: パッケージの `third_party/gmp/` に `NOTICE.md`（`scripts/gmp/NOTICE.md`。LGPL v3 で配布すること、ソースの入手先、差し替えの手順）、`BUILD-INFO`（`scripts/gmp-build.sh` が書く。版、ライセンス、tarball と SHA-256、入手元、改変なし、ライブラリの名前、リンクの方法、configure の設定）、ライセンス文 3 つを入れる。SBOM の GMP の項目に、版、purl、同梱したライブラリの SHA-256、tarball の URL と SHA-256、`domainc:linking=dynamic`、同梱の位置、`NOTICE.md` の位置、改変なしを書く。macOS の libgmp は `MACOSX_DEPLOYMENT_TARGET=11.0` でビルドする（指定しないと、ビルドした機械の版〔26.0〕より古い macOS 向けにならない。Lean の toolchain の実行ファイルは 11.0）。
- #293: `scripts/gmp-check.sh`（`scripts/license-check.sh` が呼ぶ）で「検証」の 5 項目を確かめる。読み込まれたファイルは、macOS は `DYLD_PRINT_LIBRARIES`、Linux は `LD_DEBUG=libs` で見る。差し替えは、worker と libgmp だけを一時ディレクトリに写し、libgmp がないと起動しないこと、内容を変えた libgmp（macOS は `install_name_tool -add_rpath` と ad-hoc 署名、Linux は `objcopy --add-section`）が読み込まれることで確かめる。`scripts/check.sh` は、13 通りの壊したパッケージを、それぞれ想定した検査の文で拒否することを確かめる。別の libgmp を読み込ませる負のテストのために、`GMP_CHECK_LIBRARY_PATH` を worker の起動時だけローダーの探索パスとして渡す（macOS は `/usr/bin/env` を通ると `DYLD_*` を消すため、直接は渡せない）。license-check の静的リンクの検出は、worker が**定義する**記号だけを見るようにした（GMP の記号は未定義の参照として残るため）。
- #294: README・SECURITY.md・docs/distribution.md・docs/security/d15-inventory.md・ADR-0001・ADR-0007 を、GMP の扱いが決まったことに合わせた。release.yml を workflow_dispatch で実行し、両 OS の成果物に GMP の同梱物（`compiler/.lake/gmp/lib/` の libgmp、`third_party/gmp/` の 5 ファイル）と SBOM の GMP の項目がそろうことを確かめた（run 52322204266。macOS は 1 回目に runner が割り当てられず、2 回目に success）。#25 と #6 を閉じる。
- #307（再現できるビルド）: macOS の `libgmp.10.dylib` は、ビルドするディレクトリによって SHA-256 が変わっていた。違いは LC_UUID（16 バイト）と、それを含むヘッダの ad-hoc 署名のハッシュだけだった。原因は、libtool がビルドしたディレクトリの絶対パスを install name にしてリンクし、ld がそれを含めて UUID を作ることだった（後で `install_name_tool -id` で書き換えても UUID は残る）。GMP を固定の prefix（`/domainc-gmp`）で configure し、`make install DESTDIR=...` で入れてから `compiler/.lake/gmp` に写すことにした。念のため `-ffile-prefix-map=<root>=.` も付ける。GMP のソースは変えていない。別々の 2 つのディレクトリで clean にビルドし、libgmp と `BUILD-INFO` の SHA-256 が一致することを、macOS arm64 と Linux（Docker の ubuntu:24.04）で確かめた。Linux はもとから一致していて、ライブラリの SHA-256 も変わらない。2 回ビルドして比べる検査は、check.sh には足さない（GMP のビルドと `make check` を 2 回すると、macOS で約 6 分延びる）。代わりに、この記録の手順で確かめる。ビルドに使うコンパイラ・SDK・OS の版が違えば、SHA-256 は一致しない。それは再現の前提（同じツールで同じ入力）の外とする。
