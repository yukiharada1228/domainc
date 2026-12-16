# ADR-0019: 有限到達可能性探索と反例（D12）

- 状態: Accepted / 日付: 2026-12-16

## 決定
- `domainc explore --entry X [--max-states N]` は、カーネル簡約で抽出した遷移表（成功した遷移だけ）の上で、初期状態から BFS を行う。visited 集合、コマンドの列挙、前駆の情報を持つ。
- エントリは Bool の不変条件チェッカー（`State → Bool`、`invariantCheck`）を登録できる。違反する状態の集合は `Machine.badStates` をカーネル簡約して求める（ワーカーのコンパイル済みコードは使わない）。
- 結果（`result.outcome`）:
  - `complete`（終了コード 0）: 到達可能な状態をすべて訪問し、違反なし。`visited` と `unreachable`（全状態との差）を区別して返す。
  - `counterexample`（終了コード 2、`E_COUNTEREXAMPLE`）: BFS で最初に見つかった違反状態への**最短**のコマンド列。表の上で再生して検算する（`replayedTo`）。E2E では生成した JS でも同じ列を再生する。
  - `inconclusive`（終了コード 5、`W_INCONCLUSIVE`）: 上限に達した。未探索の状態については何も主張しない。
- 探索は**証明ではない**。`verification.model` とは独立に報告する。モデルが verified でも、チェッカーへの反例や inconclusive はありうる（CLI のプロトコル検査はこの組み合わせを明示的に許す）。
- Bool のチェッカーと Prop の不変条件 `Spec.Inv` の対応は検査しない（別物として扱う）。対象は有限状態だけで、無限状態の完全探索は対象外（計画書 §8）。guard 付きの抽象グラフの到達可能性は、表が全組を列挙するので、ここでは実際の到達可能性と一致する。
