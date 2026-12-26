# ADR-0046: Python バックエンド（純粋関数と façade）

- 状態: Proposed（2026-12-27。既定案で実装した。所有者の確認待ち）
- 関連: ADR-0025（Go / Rust バックエンド）、ADR-0040（Go / Rust の façade）、ADR-0032（TS の façade）、ADR-0030（emission は not_verified）、ADR-0047（クリーンアーキテクチャの構成）

## 背景
生成した純粋関数をアプリの実装に組み込む言語として、TypeScript の次に Python を対象にする（ADR-0047 の構成を TypeScript と Python で出すため）。Python の出力はこれまでなかった。

## 決定
`domainc generate --target python` は、純粋関数（IR）だけのエントリについて、1 ファイルの Python モジュール `<stem>.py` を出力する。

- **依存**: 標準ライブラリだけ（`dataclasses`、`enum`、`re`、`typing`）。Python 3.9 以降。
- **内部の表現**（モジュール内の関数だけが使う）:
  - Nat / Int は `int`（任意精度）。Nat の減算は飽和、`x / 0 = 0`、`x % 0 = x`。
  - 直積とレコードは 2 要素のタプル、和は `(0, x)` / `(1, x)`、Option は `None` / `(x,)`、Result は `(True, v)` / `(False, e)`、リストはタプル、enum は文字列。
- **関数の本体**: 式を入れ子にせず、文で出力する。`if` の連鎖は `elif` に平坦化し、`foldl` は `for` にする。Python にはインデントの深さと括弧の入れ子に上限があるので、コマンドの数だけ分岐が続いても深くならないようにする。
- **façade**（ADR-0032 / ADR-0040 と同じ方針）:
  - レコードと variant のコンストラクタは `@dataclass(frozen=True)`、variant は `Union`、Lean の enum は `Enum`。
  - 名前は Python の慣習に合わせる。関数・引数・フィールドは snake_case（`graceUntil` → `grace_until`）、enum のメンバーは大文字の snake_case（`pastDue` → `PAST_DUE`。値は Lean の名前のまま）、variant のコンストラクタは `<型名><コンストラクタ名>`（`EventTrialStarted`）。
  - Result は `Ok(value)` / `Err(error)`、Option は `Some(value)` / `None`。
  - 関数は Lean の引数を位置引数で受け取る。引数のない定義はモジュールの定数になる。
  - façade の関数は、引数を内部の表現に変換し、生成した関数を呼び、結果を戻すだけで、意味を持たない。変換のときに、型ヒントが約束すること（型、Nat が負でないこと）を確かめ、違えば `TypeError` / `ValueError` を送出する。
- **JSON**: 型ごとに `encode_<型名>(v)` / `decode_<型名>(j)`。形式は fixture と同じワイヤ形式で、TS / Go / Rust と共通。不正な入力は `ValueError`。
- **変換の実装**: JSON との変換と façade との変換は、型の記述子（タプル）で動く小さな実行時の関数にまとめる。型ごとの変換関数は生成しない。
- **テーブル**: `ENTRIES`（ワイヤの JSON → 生成した関数 → JSON）と `API`（同じことを façade 経由で行う）。テストと道具のため。
- **名前の衝突**: 型の名前が重複する、予約語である、snake_case にすると重複する、といった場合は、その型を使う関数の façade を出さない。長い名前の関数（`Domain_Bank_decide`）は常に残る。モジュールが自分で使う名前（`int`、`tuple`、`Ok` など）と `_` で始まる名前は、façade の名前に使わない。
- **対象外**: 有限状態機械（`machine`）のエントリは未対応で、明示的に拒否する（`E_TARGET`）。`--backend verified` は TypeScript だけ（ADR-0025）。

## 検証済みの範囲
- 形式検証は行っていない（`backend` / `emission` は `not_verified`）。
- e2e `TestPythonIRBackend`:
  - Account・Ledger・Bank・Subscription・Inventory と、テスト用の Variants・Options・ListOps について、testgen の fixture の全ケースを `ENTRIES` と `API` の両方で実行し、Lean の参照意味論の期待値と照合する。
  - 全 IR 構文のカバレッジ（不正な入力 6 件の拒否を含む）を照合する。
  - 変換の誤りが照合で検出されることを確かめる: 記述子の最初の 2 つの属性名を入れ替えた変異が、照合で失敗する。
  - 生成したモジュールが、上の標準モジュール以外を import しないことを確かめる。
- 開発時に `mypy --strict` が通ることを確かめた（CI では実行していない。CI に外部のパッケージを足さないため）。

## 帰結
- Python の整数と文字列の変換には桁数の上限がある（既定で 4300 桁）。それを超える Nat / Int の JSON は `ValueError` になる。
- テストに Python 3（3.9 以降）が必要になる（外部パッケージは不要）。
