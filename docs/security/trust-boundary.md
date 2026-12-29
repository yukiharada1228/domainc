# 信頼境界とセキュリティ

domainc が何を証明し、何を信頼し、何を確かめていないかの一覧です。各項目の詳細は、括弧内の ADR を見てください。

## manifest の 4 項目
生成の結果は、`domainc-manifest.json` の `verification` に 4 項目で記録します。`verified` と書くのは、下の「証明しているもの」に当たる場合だけです。

| 項目 | `verified` になる条件 | それ以外 |
|---|---|---|
| `model` | 仕様の定理（不変条件など）を Lean のカーネルが検査し、公理監査を通った（ADR-0005、ADR-0015） | 生成を拒否する |
| `ir` | `--backend verified` で、Lean の定義から IR への lowering の翻訳検証（`tv_i`・`e2e_i`）が通った（ADR-0024、ADR-0036） | `not_verified`（翻訳検証が失敗したら `W_IR_NOT_VALIDATED`） |
| `backend` | `--backend verified --target typescript` で、証明済みの `compile`（`compile_correct`）を使った（ADR-0023） | `not_verified` |
| `emission` | ない（ADR-0030 の所有者決定） | いつも `not_verified` |

## 証明しているもの
- 仕様の定理。カーネルが検査し、公理は `propext`・`Quot.sound`・`Classical.choice` だけを許す（ADR-0005）。`sorry`・`admit`・`native_decide`・独自の公理は、監査で拒否する。
- `--backend verified`（TypeScript だけ）では、IR の意味論と、出力する `JExpr` の意味論が一致すること（ADR-0023）。lowering の翻訳検証が通れば、Lean の定義と IR の一致も（ADR-0024）。
- `--arch clean` では、実行規則の**モデル**についての定理（`runtime.model.*`、ADR-0049）。生成した層がモデルどおりに動くことは証明していない（下の「確かめているが証明していないもの」）。

## 信頼するもの
- Lean 4（`compiler/lean-toolchain` で固定）のカーネルと、worker のビルドに使った `.olean`（ADR-0005、ADR-0010）。
- Lean のコンパイラが作った worker の実行コードが、カーネルの定義と一致すること。
- 監査と生成に使う `.olean` の環境（生成もカーネルの簡約と定義に基づく。ADR-0016）。
- core（Init/Std/Lean）の `extern`/`implemented_by`。
- 出力ディレクトリの `domainc-manifest.json`（手書きファイルを守る根拠）。
- 生成したコードを動かす処理系（Node.js・TypeScript、Go、Rust、Python）と、SQLite のアダプタを使う場合の SQLite とファイルシステム（ADR-0057）。

## 確かめているが、証明していないもの（`not_verified`）
次の出力は、テストで確かめていますが、形式的には検証していません。manifest でも `not_verified` と記録します。
- **印字（emission）**: 証明済みの `JExpr` を TypeScript の文字列にする印字器を含め、すべての出力の印字（ADR-0030）。
- **既定のバックエンド**（読みやすい文の形式の TypeScript）。
- **Go・Rust の出力**（ADR-0025）。Lean の表との差分テストで確かめる。`--backend verified` は TypeScript でしか受け付けない。
- **Python の出力**（ADR-0046）。
- **façade**（TypeScript・Go・Rust・Python の、利用者向けの API の再パック。ADR-0032、ADR-0040）。意味を持たない変換だけですが、印字なので not_verified です。
- **`--arch clean` で生成する層**（ユースケース・Query 側・Read Model・配信・dispatcher・アダプタ。ADR-0047〜ADR-0058）。モデルとの適合はトレースの検査で確かめる（ADR-0050）。アダプタの耐久性は、プロセスの強制終了と再オープンで見える範囲だけで、電源断や OS のクラッシュは試していない（ADR-0056、ADR-0057）。
- 差分テスト・golden テスト・testgen の fixture は補助の確認で、証明の代わりにはなりません。

## 信頼しないもの
- Lean の警告の有無（`sorry` は警告だけでビルドが通るので、公理監査で見る）。
- worker が申告する成果物のパス（CLI が再検査する）と sha256（CLI が計算する）。
- **翻訳検証のキャッシュ**（ADR-0043）。キャッシュに当たっても、翻訳検証の定理のカーネル検査と公理監査は省かない。省くのはタクティクによる証明項の探索だけなので、キャッシュの中身を書き換えても、通らない証明が `verified` になることはない。キャッシュのキーは、キャッシュ形式とプロトコルの版、domainc と worker の実行ファイル、コンパイラの `.olean` 全体、Lean のツールチェーン、`domainc.toml`、プロジェクト側のドメインのソースから作る（`internal/tvcache`）。

## 未信頼のプロジェクト
Lean のマクロ・エラボレータ・ビルド処理は任意のコードを実行できます。**未信頼の Lean プロジェクトを domainc で安全に扱えるとは主張しません**。`verify` もソースをエラボレートします。隔離して実行する機能は、将来の別の機能です。

## プロジェクト側のドメイン（#83、ADR-0033）
- `domainc.toml` に `[trust] run_project_lean = true` を書いたプロジェクトでは、`[[domain]]` の Lean ソースを、固定したツールチェーンの `lean` で `.domainc/build` にコンパイルして読み込む。**このとき、そのプロジェクトの Lean コード（マクロ、`#eval`、エラボレータ）が実行される**（`make` や `npm install` と同じ性質）。信頼できるリポジトリでだけ許可すること。
- 許可がなければ、プロジェクトの Lean コードは一切実行しない。CLI は `E_PROJECT_LEAN_NOT_TRUSTED` で拒否し、出力ディレクトリも作らない。
- 外部から持ち込まれた `.olean` は読み込まない（ビルドディレクトリは毎回作り直す）。
- 検証の健全性は変わらない。カーネル検査、公理監査、許可リスト方式の lowering、翻訳検証、検証ゲートは、組み込みのエントリと同じものを適用する。組み込みのエントリ名やコンパイラのモジュール名との衝突は拒否する。

## 出力
相対パスだけを受け付け、`..` や symlink を経由した逸脱を拒否する。成果物はフラットなファイル名だけ。手書きのファイルは上書きしない。失敗したときはロールバックして、既存の成果物を残す（ADR-0008）。SIGINT/SIGTERM でキャンセルし、staging を削除する。SIGKILL のときは `.domainc-staging-*` が残ることがある。

## 配布物
- アーカイブの横に SHA-256 のチェックサム（`.tar.gz.sha256`）を置き、install smoke が展開する前に照合する（ADR-0007、#264）。チェックサムは途中の破損を見つけるもので、チェックサムも差し替えられる改ざんは防げない。
- パッケージに CycloneDX 1.5 の SBOM を入れ、`scripts/license-check.sh` がパッケージの worker と版に照らして検査する（ADR-0007、#263）。
- tag からのリリースでは、アーカイブを GitHub artifact attestation で署名する（長期の鍵なし。`gh attestation verify` で確かめる。ADR-0007、#279）。release workflow と、それが使う action（`actions/attest-build-provenance` など）と GitHub・Sigstore の基盤は信頼する。

## CI
- `ci.yml`・`ci-macos.yml`・`check.yml`（#313）: `permissions: contents: read`、`persist-credentials: false`、secret を使わない。
- `ci-runner.yml`（ADR-0044）: `workflow_run` で動き、`github.token` に次の権限だけを与える。secret は使わない。
  - `contents: read`、`checks: read`（ジョブの annotation を読む）
  - `statuses: write`（commit status `ci/runner`・`ci/runner-macos` を付ける）
  - `actions: write`（runner が割り当てられなかったジョブだけを、試行 3 回目まで再実行する。テストの失敗は再実行しない）
- `release.yml`（ADR-0007、#279）: secret は使わない。既定は `contents: read`。attest の job だけ `id-token: write`・`attestations: write`、draft の Release を作る job だけ `contents: write`。tag の push か手動の実行でだけ動き、PR では動かない。
- `ci-runner.yml` は `workflow_run` で動くので、checkout するのは既定のブランチのコードで、PR のコードは実行しない。PR について読むのは、API が返すジョブの情報だけ。
