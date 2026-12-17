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

## 3. 履歴全体に持ち上げる

```lean
theorem count_le_cap {h : List Ev} (hv : D.Valid h) : (D.replay h).count ≤ (D.replay h).cap :=
  D.replay_safe Inv (by simp [Inv, D]) step_preserves hv
```

## 避けること

- `decide` 全体を `repeat' split` で分けること。条件が入れ子になっていると、単純化の前にゴールが掛け算で増え、heartbeat の上限に達します（#78 で実際にタイムアウトしました）。
- `sorry`、`admit`、`native_decide`、独自の `axiom`。検証ゲートの公理監査で拒否されます。
