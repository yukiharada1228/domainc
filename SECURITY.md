# Security

## 報告
脆弱性は、公開の Issue・Pull Request・Discussion に書かないでください。リポジトリの所有者に非公開で連絡してください。

- 窓口: GitHub の **Private vulnerability reporting**。リポジトリの Security タブで「Report a vulnerability」を選び、非公開の報告（security advisory の下書き）を作ってください。報告は、報告者とリポジトリの管理者だけに見えます。
- 報告に書いてほしいこと:
  - 影響を受ける版（`domainc --version`）と、プラットフォーム（OS・アーキテクチャ）
  - 再現の手順（仕様のファイル、`domainc.toml`、実行したコマンド）。最小の例があると助かります
  - 期待した結果と、実際の結果
  - 影響の見立て（たとえば「証明が通っていない仕様が `verified` と記録される」「出力ディレクトリの外に書き込める」）
- 修正と公表は、報告に作られた security advisory の上で、報告者と相談して進めます。

## 対応する版
修正を出すのは、**最新のリリースだけ**です（古い版には修正を出しません）。最新版で直らない場合は、新しい版に上げてください。

| 版 | 修正を出すか |
|---|---|
| 最新のリリース | 出す |
| それより前のリリース | 出さない |
| `develop` | 修正はまず `develop` に入れ、次のリリースに含める |

公開リリースが出るまでは、`develop` だけが対象です。

## 脆弱性として扱うもの
domainc が主張していることが破れる場合です。主張の範囲は [docs/security/trust-boundary.md](docs/security/trust-boundary.md) にあります。たとえば次のものです。
- **検証の健全性**: カーネルの検査や公理監査を通っていない仕様・lowering・バックエンドが、manifest で `verified` と記録される。`sorry`・`admit`・`native_decide`・許可していない公理が監査をすり抜ける。翻訳検証のキャッシュを書き換えると、通らない証明が `verified` になる。
- **出力の安全性**: 出力ディレクトリの外（`..`・絶対パス・symlink）に書き込める。手書きのファイルを上書きする。失敗したときに既存の成果物を壊す。
- **プロジェクトの Lean コードの実行**: `[trust] run_project_lean = true` がないのに、プロジェクトの Lean コードが実行される。外部から持ち込まれた `.olean` が読み込まれる。
- **配布物**: パッケージの中身が SBOM やチェックサムと食い違う。
- **CI**: workflow が、与えた権限（docs/security/trust-boundary.md の「CI」）を超えて動く。PR のコードが書き込み権限のあるトークンで実行される。

## 脆弱性として扱わないもの
domainc が主張していないことです。不具合として、通常の Issue で報告してください。
- **未信頼の Lean プロジェクトの実行**: Lean のマクロ・エラボレータ・ビルドは任意のコードを実行できます。`[trust] run_project_lean = true` を書いたプロジェクトや、`verify` でエラボレートするソースが任意のコードを実行することは、想定どおりです。信頼できるリポジトリでだけ使ってください。
- **`not_verified` の出力の誤り**: 印字（emission）、既定のバックエンド、Go・Rust・Python の出力、façade、`--arch clean` で生成する層は、テストで確かめていますが証明していません。これらが仕様と違う動きをするのは不具合です。ただし、manifest がそれらを `verified` と記録していれば、上の「検証の健全性」に当たります。
- 信頼しているもの（Lean のカーネルとツールチェーン、Node.js・Go・Rust・Python の処理系、SQLite、ファイルシステム）そのものの欠陥。それぞれの開発元に報告してください。パッケージに同梱した GMP（`compiler/.lake/gmp/lib/`、ADR-0061）の欠陥も GMP の開発元に報告してください。同梱の libgmp は差し替えられます（`third_party/gmp/NOTICE.md`）。

## 信頼境界（要約）
詳細は [docs/security/trust-boundary.md](docs/security/trust-boundary.md)。
- 証明を検査するのは Lean 4 のカーネル（`compiler/lean-toolchain` で固定）。許可する公理は `propext`・`Quot.sound`・`Classical.choice` だけ（ADR-0005）。
- manifest の `verification` は 4 項目（`model`・`ir`・`backend`・`emission`）。`emission` はいつも `not_verified`。Go・Rust・Python の出力と façade は `not_verified`。
- 出力: 相対パスだけを受け付け、symlink を経由した逸脱を拒否し、手書きのファイルを上書きせず、失敗したらロールバックする。
- 配布物: SHA-256 のチェックサムと、CycloneDX 1.5 の SBOM を付ける。GMP（LGPL）は動的リンクで、共有ライブラリ・ライセンス文・ソースの入手先を同梱する（ADR-0061）。リリースのアーカイブは GitHub artifact attestation で署名する（`gh attestation verify` で確かめる）。
- 依存とライセンス: [docs/security/licenses.md](docs/security/licenses.md)。
