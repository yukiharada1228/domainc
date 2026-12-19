# 信頼境界とセキュリティ（P1 時点）

## 信頼するもの
- Lean 4.24.0 のカーネルと、worker のビルドに使った `.olean`（ADR-0005）。
- Lean コンパイラが生成した worker 実行コードがカーネル定義と一致すること。
- 未検証の TS/Mermaid エミッタ（差分テスト・golden テストで補助）。
- 監査と生成に使う `.olean` 環境（生成も同じ環境のカーネル簡約・カーネル定義に基づく。ADR-0016）。
- core（Init/Std/Lean）内の `extern`/`implemented_by`。
- 出力ディレクトリの `domainc-manifest.json`（手書きファイル保護の根拠）。

## 信頼しないもの
- Lean の警告の有無（`sorry` は警告のみでビルドが通る）。
- worker の申告する成果物パス（CLI が再検査）と sha256（CLI が計算）。

## 未信頼プロジェクト
Lean のマクロ・elaborator・ビルド処理は任意コードを実行し得る。**未信頼の Lean プロジェクトを domainc で安全に扱えるとは主張しない**。隔離実行は将来の別機能。

## プロジェクト側のドメイン（#83、ADR-0033）
- `domainc.toml` に `[trust] run_project_lean = true` を書いたプロジェクトでは、`[[domain]]` の Lean ソースを、固定ツールチェーンの `lean` で `.domainc/build` にコンパイルして読み込む。**このとき、そのプロジェクトの Lean コード（マクロ、`#eval`、エラボレータ）が実行される**（`make` や `npm install` と同じ性質）。信頼できるリポジトリでだけ許可すること。
- 許可がなければ、プロジェクトの Lean コードは一切実行しない。CLI は `E_PROJECT_LEAN_NOT_TRUSTED` で拒否し、出力ディレクトリも作らない。
- 外部から持ち込まれた `.olean` は読み込まない（ビルドディレクトリは毎回作り直す）。
- 検証の健全性は変わらない。カーネル検査、公理監査、許可リスト方式の lowering、翻訳検証、検証ゲートは、組み込みのエントリと同じものを適用する。組み込みのエントリ名やコンパイラのモジュール名との衝突は拒否する。

## 出力
相対パスのみ、`..`・symlink 逸脱の拒否、成果物はフラットなファイル名のみ、手書きファイル非上書き、失敗時ロールバックによる既存成果物保持（ADR-0008）。SIGINT/SIGTERM でキャンセルし staging を削除する。SIGKILL 時は `.domainc-staging-*` が残り得る。

## CI
`permissions: contents: read`、`persist-credentials: false`、secret 不使用。
