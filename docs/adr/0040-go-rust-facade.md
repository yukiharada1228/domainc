# ADR-0040: Go / Rust の façade（名前付きの型と位置引数の公開 API）

- 状態: Accepted（2026-12-20）
- 関連: #155（Go）、#156（Rust）、ADR-0032（TS の façade）、ADR-0030（emission は not_verified）

## 背景
承認ワークフロー（4 つ目の題材）で、生成した Go をアプリから使おうとした。Go / Rust の出力は、右に入れ子のタプル（`Pair` / `Sum`）を 1 つ受け取る関数だけで、レコードのフィールド名、enum、variant のコンストラクタ名が型に現れなかった。アプリ側で入れ子を手で組む必要があり、組み方を誤っても型エラーにならない。TS には façade（ADR-0032）がある。

## 決定（Go。#155）
生成ファイルの末尾に、次の façade を出力する。
- **型**:
  - レコード: `type Request struct { Id *big.Int; …; Status Status }`（フィールド名は先頭を大文字にする）
  - enum: `type Status string` と定数 `StatusPending` など
  - variant: `type Command interface { isCommand() }` と、コンストラクタごとの struct `CommandSubmit{Id, Applicant, Amount}`
- **関数**: Lean の名前の最後の成分の先頭を大文字にした名前で、Lean の引数名を位置引数にする（`func Decide(s State, c Command) Result[[]Event, Error]`）。
- **変換**: 型ごとに、ワイヤ形式との変換関数 `toW{i}` / `fromW{i}` を生成する。façade の関数は、引数を変換し、既存の関数を呼び、結果を戻すだけで、意味を持たない。
- **テーブル `API`**: ワイヤの JSON を受け取り、名前付きの型に変換して façade を呼び、結果をワイヤの JSON に戻す（テストと道具のため）。
- **名前の衝突**: 型の名前が重複する、予約語である、識別子にできない、といった場合は、その型を使う関数の façade を出さない。長い名前の関数（`Approval_decide`）は常に残る。

## 検証済みの範囲
- façade は印字だけなので、emission と同じく `not_verified`。
- e2e では、Go の出力を使うすべての例について、testgen の fixture の各ケースを `Entries`（ワイヤ）と `API`（façade）の両方で実行し、期待値と照合する。
- 変換の誤りが照合で検出されることも確かめる: 変換で最初の 2 つのフィールドを入れ替えた変異が、照合で失敗する。

## Rust（#156）
同じ方針で別に実装し、この ADR に追記する。
