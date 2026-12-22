# ADR-0042: step の証明の定型を展開するタクティク `decide_ok`

- 状態: Accepted（2026-12-22）
- 関連: #199（epic）、#200、ADR-0028（データ Decider）、ADR-0041（KeyedList）

## 背景
データ Decider の `step_preserves` は、コマンドごとに同じ手順を書いていた: `simp only [decide] at hd`、失敗分岐ごとの `split at hd; · simp at hd`、`rename_i` で仮定に名前を付ける、`simp at hd; subst hd`、`simp only [DataDecider.evolveAll, List.foldl, decider, evolve]`。approval と reservation の 3 つの step の証明（362 行）に `split at` が 56 回、`rename_i` が 23 回あった。`rename_i` は分岐の順番で名前が決まるため、decide に分岐を足したり条件を入れ替えたりすると、無関係なコマンドの証明まで壊れる。

## 決定
`DomainC.DecideOk` にタクティク `decide_ok hd` を加える（モジュール `DomainC.Model.DecideOk`）。使う仕様が `import DomainC.Model.DecideOk` を書く。`DomainC.Model.DataDecider` からは import しない: タクティクの実装は `import Lean` を必要とし、仕様を読み込むたびに Lean 全体の読み込みが加わる（`import DomainC.Model.DataDecider` だけのファイルの elaborate が 0.18 秒 → 0.62 秒。e2e は多数の仕様を elaborate するため、負荷の高い環境で 10 分の上限を超えた）。タクティクを使わないドメインの時間は変わらない。`decider.step_preserves_of Inv fun s c evs hs hd => by cases c with | … => decide_ok hd; …` の形で使う。

- `hd`（`decider.decide s c = .ok evs` または `decide s c = .ok evs`）の decider と decide を展開し、`split at hd` を繰り返す。`.error _` になった分岐は閉じる
- 残った分岐で、split が入れた仮定に名前を付ける:
  - `if` の条件: 反対側の分岐が `.error e` なら `h_e`（例 `h_insufficientStock`）。同じエラーを守る 2 つ目以降は `h_e_2`、…
  - `match` の等式: 照合した関数の名前で `h_f`（例 `h_findItem : findItem s sku = some i`）
  - `match` で得た値: パターンに書いた名前（`| some i =>` なら `i`）。使われない一般化された判別式は消す
  - どれにも当たらない条件は `h_cond`
- `.ok l` になった分岐では `evs` を `l` で置き換え、`evolveAll`・`List.foldl`・decider・`evolve` を展開したゴールを残す。ゴールのタグは元のもの（`cases c` ならコマンド名）。成功の分岐が複数あるときは `ok1`、`ok2`、…を付ける
- 展開できない分岐（`.ok` / `.error` にならず split もできない）では、「decide_ok: case '<タグ>': after the conditions [<名前>] …」とその時点の式を示すエラーにする

## 読み込みのコスト
使う仕様では、verify と generate のたびにタクティクの実装が依存する Lean のモジュールの読み込みが加わる（#207 で約 0.1 秒に縮めた。下の追記）。worker が同じモジュールを段階ごとに読み込み直していた問題は #206 で直した。approval / reservation での実測は epic #199 に記録する。

## 名前の安定性
名前はエラーのコンストラクタ名、パターンの変数名、照合した関数名から決まり、分岐の順番には依存しない。例外は、同じエラーを守る条件が複数あるときの `_2` などの番号で、これはその条件どうしの順番に依存する（ガイドに書く）。

## 信頼境界
- 変わらない。タクティクは証明項を作るだけで、カーネルがすべて検査する。使うのは `simp only`・`split`・`subst`・`simp`（`Except` のコンストラクタの不一致）で、新しい axiom はない。tv-selftest で、タクティクを使った証明が [propext, Quot.sound] だけに依存することを確かめる
- 公開する名前: タクティク `decide_ok`、名前空間 `DomainC.DecideOk`、付ける仮定の名前の規則（上記）。名前の規則を変えると利用者の証明が壊れるため、変えるときは ADR で扱う

## 検証
tv-selftest `decideOk`:
- 小さいドメインで、decide に無関係な分岐（`.error .big`）を足し、条件の順番を入れ替えた変異を作る。`decide_ok` を使った証明は、元の仕様でも変異でも変更なしで通る。`split` / `rename_i` の証明は、元の仕様では通り、変異では壊れる
- `decide_ok` を使った証明の axiom は [propext, Quot.sound] だけ
- 展開できない分岐（不透明な関数を返す decide）で、コマンド名（`put`）と通った条件（`[h_zero]`）を含むエラーになる

## 追記: 例の書き直し（#202）
- `examples/approval` の `step_preserves`、`examples/reservation` の `step_preserves` / `step_full` を `decide_ok` で書き直した。定理の主張と `domainc.toml` の `safety` は変えていない。2 つの仕様は `import DomainC.Model.DecideOk` を加えた
- reservation に補題 `close_items`（cancel / expire / fulfill で共通の、item の更新後も等式と在庫の上限が保たれること）を加えた。safety には登録しない（`step_full` の補助）
- 行数（空行を除く）: approval step_preserves 93 → 44、reservation step_preserves 94 → 34、step_full 175 → 103（`close_items` 15 行を加えて合計 362 → 196、−46%）。`split at` 56 → 0、`rename_i` 23 → 0
- user-smoke の METRICS に、両方の例の step の証明の行数を出す

## 追記: import の範囲（#207）
- `DomainC.Model.DecideOk` は `import Lean` をやめ、`Lean.Elab.Tactic.ElabTerm` と `Lean.Meta.Match.MatcherApp.Basic` だけを import する。`simp` / `split` / `subst` は Lean に組み込みのタクティクなので、利用者の仕様からも使える
- import だけのファイルの elaborate（中央値）: `DomainC.Model.KeyedList` 0.18 秒、`import Lean` 0.72 秒、`DomainC.Model.DecideOk` 0.30 秒。上の「読み込みのコスト」の 0.4 秒は約 0.1 秒になる
- 動作は tv-selftest `decideOk` で確認（すべて PASS のまま）
