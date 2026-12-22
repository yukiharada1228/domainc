# 不変条件の保存証明の定型（データ付き Decider）

データ付き Decider（`DataDecider`）の不変条件 `Inv` が、すべての正当な履歴で成り立つことを示す手順です。動く例は `compiler/Tests/Fixtures/ProofRecipe.lean` と `examples/subscription/Subscription.lean` にあります（CI でビルドされます）。

## 1. step の証明をイベントの証明に置き換える

```lean
theorem step_preserves : ∀ s c t, Inv s → D.step s c = .ok t → Inv t :=
  D.step_preserves_of Inv fun s c evs hs hd => by
    ...  -- hd : decide s c = .ok evs、ゴール : Inv (D.evolveAll s evs)
```

`DataDecider.step_preserves_of` を使うと、`Except.map` の処理を書かずに済みます。`step_ok_iff` は、`step` が成功する条件をイベントで表したものです。

## 2. 有限な部分で場合分けし、残りの条件は by_cases にする

```lean
  D.step_preserves_of Inv fun ⟨md, n, cap⟩ c evs hs hd => by
    simp only [Inv, D] at *
    by_cases hlt : n < cap <;>              -- decide の中の、enum 以外の条件
    cases hk : c.kind <;> cases md <;>      -- コマンドの kind と状態の enum フィールド
      simp [decide, hk, hlt] at hd <;> subst hd <;>
      simp [DataDecider.evolveAll, evolve] <;> omega
```

- 状態のレコードは無名コンストラクタで分解し、enum フィールドを `cases` できるようにします。
- `decide` の中にある enum 以外の条件（`n < cap`、`c.plan = s.plan` など）は、先に `by_cases` で分けておきます。こうすると `simp` がイベント列を計算しきれます。
- 金額の不等式は `omega` で閉じます。乗算や除算が入るものは、先に補題にしておきます（例: Subscription の `prorate_le`）。

## 2b. 条件の多い decide は `decide_ok` で展開する（#200、ADR-0042）

リストやレコードを持つ状態で、コマンドごとに `if` / `match` の条件が続く decide は、`decide_ok` で展開します。仕様に `import DomainC.Model.DecideOk` を加えます。

```lean
theorem step_preserves : ∀ s c t, Inv s → decider.step s c = .ok t → Inv t :=
  decider.step_preserves_of Inv fun s c evs hs hd => by
    cases c with
    | hold id sku customer qty ttl =>
      decide_ok hd
      -- 失敗の分岐は閉じている。残るのは成功の分岐だけで、次の名前が付く:
      --   h_badQuantity : ¬qty = 0、h_badQuantity_2 : ¬ttl = 0（同じエラーの 2 つ目）
      --   i : Item、h_findItem : findItem s sku = some i（`| some i =>` と照合した関数）
      --   h_insufficientStock : ¬i.stock < i.reserved + qty
      -- ゴールは evolve を 1 段展開した形: Inv { s with items := …, bookings := … }
      ...
    | confirm id => decide_ok hd; exact …
```

- 条件の仮定の名前は、反対側の分岐のエラーのコンストラクタ名（`h_<エラー>`）です。`match` で得た値はパターンに書いた名前、`match` の等式は照合した関数の名前（`h_<関数>`）です。分岐の順番には依存しないので、decide に分岐を足したり条件を入れ替えたりしても、ほかのコマンドの証明は壊れません。同じエラーを守る条件が複数あるときだけ、2 つ目以降に `_2`、`_3` が付きます。
- 成功の分岐が複数あるコマンドでは、ゴールが複数残り、タグに `ok1`、`ok2` が付きます。
- 証明が閉じないと、verify は「unsolved goals」とともに `case <コマンド>` と名前の付いた条件を表示します。decide が `.ok` / `.error` に展開できない（別の関数の結果を返すなど）場合は、`decide_ok: case '<コマンド>': after the conditions [...]` のエラーになります。その関数を `simp only [f] at hd` で先に展開するか、decide の中に書きます。
- `decide_ok` の実装は Lean のタクティクのモジュールに依存するため、使う仕様の verify と generate にその読み込み（0.1 秒程度。#207）が加わります。
- 動く例: `examples/approval`、`examples/reservation` の `step_preserves` / `step_full`。

## 3. 履歴全体に持ち上げる

```lean
theorem count_le_cap {h : List Ev} (hv : D.Valid h) : (D.replay h).count ≤ (D.replay h).cap :=
  D.replay_safe Inv (by simp [Inv, D]) step_preserves hv
```

## 避けること

- `decide` 全体を `repeat' split` で分けること。条件が入れ子になっていると、単純化の前にゴールが掛け算で増え、heartbeat の上限に達します（#78 で実際にタイムアウトしました）。
- `split at hd` と `rename_i` で分岐を外すこと。名前が分岐の順番で決まるため、decide の変更で無関係なコマンドの証明が壊れます。`decide_ok` を使います。
- `sorry`、`admit`、`native_decide`、独自の `axiom`。検証ゲートの公理監査で拒否されます。
