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

## 決定（Rust。#156）
Go と同じ方針で、生成ファイルの末尾に次を出力する。
- **型**:
  - レコード: `pub struct Request { pub id: BigInt, … }`（フィールド名は Lean のまま）
  - Lean の enum: `pub enum Status { Pending, … }`
  - variant: `pub enum Command { Submit { id, applicant, amount }, … }`
  - どれも `Clone`、`Debug`、`PartialEq` を derive する
- **関数**: 引数は参照で受け取る（`pub fn decide(s: &State, c: &Command) -> Result<Vec<Event>, Error>`）。
- **変換と `call_api`**: 変換は `to_w{i}` / `from_w{i}`（参照から所有値へ）。`call_api` は JSON → façade → JSON。
- **名前の衝突**: 名前が Rust の予約語、生成コードの補助関数名、または重複する場合は、façade を出さない。`f_…` の関数は常に残る。
- **検証の範囲**: Go と同じ。e2e で、fixture の全ケースを `call_entry` と `call_api` の両方で照合する。変換で最初の 2 つのフィールドを入れ替えた変異が、照合で失敗することも確かめる。

## 追記: façade の型の JSON（#163）
façade に名前を付けた型ごとに、fixture と同じワイヤ形式の JSON との変換を生成する（イベントストアへの保存、fixture の読み込み、言語間の比較のため）。
- Go: `Encode<型名>(v) any` / `Decode<型名>(j any) (型, error)`。`encoding/json` の `json.Marshal` / `json.Unmarshal`（`any` への読み込み）と組み合わせて使う。
- Rust: `encode_<型名の snake_case>(&v) -> Json` / `decode_<…>(&Json) -> Result<型, String>`。テキストとの変換は `Json::dump` / `Json::parse`。
- 中身は、既存のワイヤのコーデックと façade の変換を合成するだけ。名前が façade の関数と衝突する場合は出力しない。not_verified。
- e2e `TestFacadeJSON`（承認ワークフロー）で、次を確かめる。
  - testgen の decide / evolve / replay の全ケースが、Decode → façade → Encode で期待値と一致する
  - 不正な JSON（余分なキー、負の Nat、未知のコンストラクタ）は Decode でエラーになる

## 追記: TS の façade の型の JSON（#165）
TS の façade（ADR-0032）にも、型ごとの `encode<型名>(v): unknown` / `decode<型名>(j: unknown): Result<型, string>` を生成する。形式は Go / Rust と同じワイヤ形式。
- façade の型は両 backend で同じ（#115）なので、façade の型の記述子で動く小さな実行時の関数（`jsonEnc` / `jsonDec`）を、両 backend に共通で出力する。
- not_verified。e2e `TestTSFacadeJSON` で次を確かめる。
  - 両 backend で、fixture の decide / evolve / replay の全ケースが、decode → façade → encode で期待値と一致する
  - 不正な JSON は decode でエラーになる
  - テキストを経由した往復で、元の値に戻る
