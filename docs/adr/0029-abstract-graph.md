# ADR-0029: 抽象状態グラフ（P7 / D21）

- 状態: Accepted / 日付: 2026-12-17

## 決定
- `domainc graph --entry X` は、有限状態機械については正確な遷移図を出力する（カーネル簡約で抽出したデータから）。
- `--abstract` は、状態が無限の Decider（例: Bank）について、**観測された遷移だけ**からなる抽象グラフを出力する。
  - エントリは抽象化 `(absState, decide, evolve)` を登録する。いずれも lowering した IR の関数。
  - testgen と同じ境界値のサンプル状態とコマンドに IR 評価器で `decide`→`evolve` を適用し、`absState s --(コマンドの種別)--> absState s'` の辺を記録する。各辺には具体的な証人（サンプル）がある。
  - 任意で、Bool の述語（`abstractDomain`、例: 不変条件の Bool 版 `isValid`）を登録すると、サンプル状態をそれが真になるものに絞る。Bank では `replay_isValid`（正当な履歴を replay すれば必ず真）を証明して、Prop の不変条件と結び付けている。
- **保証しないこと**（計画書 §8）: 抽象グラフは、観測された振る舞いの部分集合（under-approximation）。辺がないことや到達しない抽象状態は何も示さない。Mermaid のコメントと情報診断 `I_ABSTRACT_UNDERAPPROX` で毎回明示する。証人の辺も、サンプル状態が実際に到達可能であることまでは主張しない。
