# ADR-0014: IR → TypeScript バックエンドと値の JSON 形式（D09）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- バックエンドは**型検査済みの `IR.Def` だけ**を入力とする（未型検査の IR からは生成しない）。出力は strict・外部依存ゼロの単一モジュール。
- 型の対応: `nat` → ブランド型 `Nat`（`bigint & {__brand:"Nat"}`）、`int` → `bigint`、`prod` → `readonly [A, B]`、`named` → readonly オブジェクト、`sum`/`option`/`result` → `_tag` 付きの union、`enum` → 文字列リテラルの union、`unit` → `null`。
- 意味: Nat の減算は生成モジュール内の `natSub`（0 で飽和、Lean と同じ）。除算・剰余は IR に存在しない。`let`/`case` は `const` と `if` ブロックに変換し、入力を変更しない（差分テストのハーネスで入力が変わらないことを検査）。
- 入力境界: エントリごとに `decode_<fn>_arg` / `encode_<fn>_result` を生成する。値の JSON 形式は `DomainC.IR.Value` と同一（bigint は `{"$nat": "<10進>"}` / `{"$int": …}`）。負の Nat・非正規の10進表記・JSON 数値は拒否する。Lean 側の `Ty.decode` も同じ規則で拒否する。
- 呼び出しは定義表の参照（#50 で解消）。TS では各関数を 1 回だけ出力し、`export` はエントリに限る。
- 構造体は IR の `Ty.named name fields t`（意味は `t` と同一の名前付きの包み、`Expr.wrap`/`unwrap`）として lowering し、TS では `{ readonly balance: Nat; readonly frozen: boolean }` の readonly オブジェクト型になる。値の JSON 形式はフィールド名をキーとするオブジェクト（余分なキーは拒否）。フィールド名は識別子規則と重複禁止で検査する（#49）。
- 関数名は IR の安定 ID の `.` を `_` に置換したもの（ASCII 英数字と `_` のみ。それ以外の文字と予約語は拒否）。
- worker の `eval` メソッドは Lean の IR 評価器（`Expr.eval`）で値を計算し、差分テストの基準とする。

## 未証明
`backend`/`emission` は not_verified。Lean の IR 評価と生成 JS の一致は差分テスト（Account 15 件）と golden による補助的な確認であり、形式証明ではない（P6 #26/#27）。
