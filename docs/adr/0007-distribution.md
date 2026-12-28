# ADR-0007: 配布方式（暫定）

- 状態: Accepted（ローカルのパッケージ化・チェックサム・SBOM。署名と配布チャネルは 2026-12-28 所有者決定、#279）。GMP（LGPL）は 2026-12-28 に方針 B（動的リンクと同梱）に決まった（ADR-0061）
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

## 追記: パッケージに入れるライブラリの .olean（#239）
- 問題: `scripts/package.sh` は worker だけをビルドしていた。`compiler/.lake/build` を消した直後に package.sh だけを実行すると、`DomainC`、`DomainC.Model.DecideOk`、`DomainC.IR.Show` の `.olean` を含まないパッケージができ、`DecideOk` を import する利用者の仕様（approval、reservation）は check も生成も失敗した。check.sh では、前の段のテストのビルドでこれらが作られるので、CI では表に出なかった
- 決定:
  - package.sh は、worker と lakefile のライブラリ `DomainC` の両方をビルドする。ビルドの対象は lakefile の定義（`lake build DomainC domainc-worker`）で決め、モジュール名の一覧は書かない
  - パッケージの DomainC のソースそれぞれに `.olean` があることを `scripts/package-check.sh` で確かめ、欠けていれば package.sh を失敗させる
  - check.sh は、ほかの Lean のビルドより先にパッケージを作る。clean な実行では、install smoke と user smoke が、package.sh だけでビルドしたパッケージを使う。あわせて、`.olean` を 1 つ消したパッケージを package-check.sh が拒否することを確かめる
- パッケージの中身は、意図していたもの（利用者が import するライブラリ全体）に戻る。形式は変えない


## 追記: パッケージの SBOM の検査（#263）
- 問題: license-check の「worker に静的リンクされたライブラリが SBOM にある」照合は一度も働いていなかった。`set -o pipefail` の下で `nm | grep -q` を条件にしていたため、grep が先に終わると nm が SIGPIPE で落ち、条件がいつも偽になった。照合先も package.sh の文面で、コメントにも一致した。package.sh から GMP の項目を消しても `LICENSE CHECK OK` になった
- 決定:
  - `scripts/license-check.sh` は引数にパッケージのディレクトリを取り、パッケージに入った `sbom.cdx.json` を JSON として検査する（CycloneDX 1.5、domainc・lean4・Go 標準ライブラリの版、静的リンクされたライブラリがライセンス付きで載っていること）。静的リンクの検出は、パッケージの中の worker の `nm` の出力を変数に取ってから行う
  - check.sh はアーカイブを展開したものに対して実行し、GMP を消した SBOM を拒否することも確かめる
- パッケージの中身と SBOM の形式は変えない。検査だけを、実際に配る物に向ける

## 追記: checksum の negative test（#264）
- 問題: install-smoke は `.sha256` を照合していたが、変えたアーカイブを拒否することを確かめるテストがなかった。package.sh の冒頭コメントは、作っていない `SHA256SUMS` と書いていた
- 決定: check.sh は、1 バイト足したアーカイブ（gzip としては読める）を install-smoke が checksum の不一致で拒否することを確かめる。コメントは実物（アーカイブの横の `.tar.gz.sha256`）に合わせる。checksum の形式は変えない

## 追記: 報告窓口と対応する版（#277、2026-12-28 所有者決定）
- 脆弱性の報告窓口は、GitHub の Private vulnerability reporting とする。個人のメールアドレスは出さない。リポジトリでこの機能を有効にするのは所有者の操作（2026-12-28 時点では無効）
- 修正を出すのは最新のリリースだけとする。公開リリースが出るまでは `develop` だけが対象
- SECURITY.md の「未設定」と下書きの注記を、この決定に書き換えた

## 追記: リリース用の workflow と署名（#279、2026-12-28 所有者決定）
- 配布チャネルは GitHub Releases。GoReleaser は使わない（成果物に Lean の worker と `.olean` が入り、Go のバイナリだけの形に合わないため）。`scripts/package.sh` を GitHub Actions の matrix（ubuntu-latest、macos-latest）で動かす
- 署名は GitHub artifact attestation（`actions/attest-build-provenance@v4`）。長期の鍵を持たず、OIDC トークンで Sigstore に署名する。利用者は `gh attestation verify` で確かめる
- `.github/workflows/release.yml`:
  - `v*` の tag: package（両 OS、license-check と install-smoke を含む）→ attest → **draft** の Release（gh CLI）。tag が CLI の版と違えば失敗する
  - workflow_dispatch: package だけ（成果物は workflow の artifact）。attest も Release もしない
  - 権限は job ごと。既定は `contents: read`、attest の job だけ `id-token: write` と `attestations: write`、release の job だけ `contents: write`。secret は使わない。`persist-credentials: false`
  - 新しい action は `actions/attest-build-provenance@v4`、`actions/upload-artifact@v7`、`actions/download-artifact@v8`。既存の action と同じく、メジャーバージョンの tag で指定する（ADR-0041）
- Release に添付するもの（利用者に公開する形式）: `domainc-<版>-<os>-<arch>.tar.gz`、その `.sha256`、`domainc-<版>-<os>-<arch>.sbom.cdx.json`（パッケージの中の `sbom.cdx.json` と同じ内容）
- tag を打つことと、draft を公開することは所有者が行う
