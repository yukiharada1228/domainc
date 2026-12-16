# Security

## 報告
脆弱性は公開の Issue に書かず、リポジトリ所有者に非公開で連絡してください（連絡窓口は公開前に所有者が設定します）。

## 信頼境界（要約）
詳細は [docs/security/trust-boundary.md](docs/security/trust-boundary.md)。
- 証明を検査するのは Lean 4 のカーネル（固定: `compiler/lean-toolchain`）。許可する公理は `propext`・`Quot.sound`・`Classical.choice` だけ（ADR-0005）。
- **未信頼の Lean プロジェクトを安全に扱えるとは主張しません。** Lean のマクロ・エラボレータ・ビルドは任意のコードを実行できます。`verify` はソースをエラボレートします。
- 生成コードの意味保存は証明していません（`ir`/`backend`/`emission` は `not_verified`）。差分テストは補助的な確認です。
- 出力の扱い: 相対パスのみ、symlink を経由した逸脱の拒否、手書きファイルを上書きしない、失敗時はロールバック。
- 配布物の署名は未実装です（所有者の判断待ち。ADR-0007）。SHA256 のチェックサムと SBOM（CycloneDX）を同梱します。
