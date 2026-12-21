# ADR-0008: Worker protocol v1 と終了コード

- 状態: Accepted / 日付: 2026-12-16

## 決定
- 1 リクエスト 1 プロセス。stdin に JSON リクエスト、stdout に**ちょうど 1 行**の JSON レスポンス、ログは stderr。stdout に余分な文字列があればプロトコルエラー。
- 正本は `protocol/v1.schema.json`。Go 側は未知フィールドを拒否し（`DisallowUnknownFields`）、`id`・version・status・検証値・必須配列を検査する。
- メソッド: `version`, `check`, `generate`, `table`（`table` は差分テスト用に Lean の評価結果を返す）。
- `generate`: CLI が出力先内に一時ディレクトリ（staging）を作り `outDir` として渡す。worker は固定名のファイル（`<stem>.ts`, `<stem>.mmd`）のみ書き、相対パスを `artifacts` で返す。CLI が staging に**列挙されたファイルだけ**が通常ファイルとして存在することを検査し、sha256 を**CLI 側で計算**し、manifest（`domainc-manifest.json`）とともに公開する。計画書 §11 の例では `sha256` がレスポンスに含まれるが、worker の申告を信用せず CLI が計算する設計にした。
- 終了コード: 0 成功, 1 入力/型エラー, 2 証明失敗, 3 未対応, 4 ツールチェーン/プロトコルエラー, 5 探索不確定（P4）, 6 内部エラー。

## 出力の安全性
- `--out` は相対パスのみ。`..`・絶対パス・既存のシンボリックリンク経由を拒否。
- 既存 manifest に載っていないファイル（手書き）は上書きしない。
- 成果物名はフラットなファイル名のみ（ディレクトリ不可・隠しファイル不可）。symlink されたサブディレクトリ経由の書き込みを構造的に防ぐ。
- 失敗時は staging を削除し既存成果物に触れない。公開は既存ファイルを staging 内のバックアップへ退避してから rename し、途中で失敗したら全ファイルと manifest を復元する（ロールバック）。プロセスが強制終了された場合の中間状態は残り得る（残課題）。
- CLI は worker 応答の整合性も検査する: `model=verified` なら義務が 1 件以上かつ全て `proved`、status は `ok`。worker が sha256 を申告したらプロトコルエラー。
- 手書きファイルの保護は既存 manifest の記載に依存する。manifest を手で編集・複製すると保護は効かない。
- 生成物・manifest に時刻・絶対パスを含めない。

## 追記（#175）: manifest の診断
- manifest に `diagnostics`（worker の診断のうち severity が `warning` のもの: `code`・`severity`・`message`）を記録する。`info`（`I_TRIVIAL_INVARIANT` など）はコマンドの出力だけに出す。警告がなければキーを書かない（既存の manifest は変わらない）。
- 例: `generate --backend verified` で翻訳検証が失敗したときの `W_IR_NOT_VALIDATED`。メッセージの先頭に、失敗した Lean の定義名（`failed for Reservation.evolve`）を出す。CI は manifest だけで `ir=not_verified` の理由を追える。
- 診断は情報であり、検証値（`verification`）の判定には使わない。

## 追記（#184）: 所要時間の計測
- リクエストの `params.timings: true` で、応答に `timings`（`name`・`ms` の配列）を付ける。省略時は付けない（通常の応答は変わらない）。
- 項目: モデルのゲート、`compile_correct` の監査、lowering と出力、検証用の lowering、translation validation の前置き（instances）と定義ごとの `tv` / `e2e`、worker 全体。CLI は自分で測った全体（プロジェクトのビルドと worker の起動を含む）を先頭に加える。
- 定義ごとに計るため、検証ファイルを定義ごとの塊に分けて、同じ環境・同じ順で elaborate する（`elabChunks`）。検査する定理と順序は変えない。
- `domainc generate --timings` は表を標準エラーに、`--timings-json FILE` は JSON をファイルに出す。計測値は manifest に入れない（manifest は決定的なまま）。
