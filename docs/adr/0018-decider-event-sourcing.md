# ADR-0018: Decider を正本とするイベントソーシング（ES Epic, E00）

- 状態: **Proposed**（優先度・フェーズ配置は所有者の判断待ち。既定案で作業を進める）
- 日付: 2026-12-16

## 文脈
ES Epic（#35）は計画書の範囲外の拡張。所有者の判断が必要な事項（優先度、計画書 P2〜P7 との関係）が未確定のため、既定案で ADR を Proposed とし、所有者の判断に依存しない部分から進める。

## 既定案（決定内容）
1. **配置**: P3 の Rule DSL（ADR-0017）の上に Decider を構築し、P4 より前に E01〜E05 を進める。データ付きイベント（E06〜E08）は IR の拡張に依存するので後回し。
2. **正本**: `DeciderSystem`（規則は `emit イベント列` / `deny エラー`、状態の更新は `evolve : State → Event → State` だけ）。規則に遷移先を書かない。遷移先は `evs.foldl evolve src` で**導出する**ので、二重の仕様にならない。`RuleSystem` へ変換して、`step`・`Rel`・`step_iff_rel`・表・TS・図を再利用する。
3. **永続化・並行制御・配信・スナップショットの保存は対象外**（計画書 §1 の非目標）。DomainC はイベントを値として返すだけ。
4. 証明する性質: decide と evolve の整合（構成により成立）、replay の合成則、正当な履歴の replay で不変条件が保たれること（Replay Safety）、終端状態、既存の `step` との等価性（Order）。
5. **不正な履歴**: `evolve` は全域関数で、どんなイベント列でも受け付ける。正当性は帰納的な `Valid` 履歴として別に定義し、安全性の定理は `Valid` を前提とする（不正な履歴の replay を安全とは主張しない）。

## 所有者に求める判断
- ES を P4 より優先してよいか（既定案: よい）。P3 の Rule DSL への統合方針（既定案: Decider は RuleSystem の上の層として共存する）。

## 実装（E01〜E05）
- `DomainC.DeciderSystem`（`compiler/DomainC/Model/Decider.lean`）: 規則は `emit`/`deny` だけを持つ。`toRuleSystem` は遷移先を `evolveAll src evs` で導出する。
- カーネルで検査した汎用定理（許可公理は propext・Quot.sound のみ）:
  - `decide_consistent`: decide の遷移先 = 出したイベントを evolve で畳み込んだもの
  - `step_eq_fold`: `step s c = (decideEvents s c).map (evolveAll s)`（Decider の法則）
  - `replay_append`: replay の合成則
  - `Valid`（帰納的な正当な履歴）と `replay_safe`: 正当な履歴を replay すると不変条件が保たれる
  - `valid_snoc_step`: 正当な履歴の延長は step と一致
  - `toMachine_step`: 生成機械の step = Decider の step
- Order の Decider（E02）: `decider_step_eq`（P1 の `step` と全組で等価）、`step_is_fold`、排他性、出荷後キャンセル不可、終端、replay の具体例。
- 検証ゲート（E04）: Decider を登録したエントリでは、上の汎用定理を `generic.decider.*` として必須の義務にする。欠落・sorry・implemented_by の場合は既存のゲートで生成を拒否する。
- 生成（E05）: TS に `OrderEvent` 型、`events`、`evolve`、`replay`、`decide` を出力し、Mermaid の辺にイベントを付ける。E2E で、Lean と JS の遷移表とイベントの一致、JS 側での Decider の法則（全 20 組）、replay の合成則（全接頭辞）、replay の値がカーネルで証明した例と一致すること、P1 の Order の遷移表と一致することを検査する。
- 未証明: 生成 TS の `evolve`/`replay`/`decide` の意味保存（差分テストによる補助的な確認のみ）。
