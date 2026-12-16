# ADR-0028: データを持つ Decider・Projection・スキーマの進化（ES Epic E06〜E08）

- 状態: Accepted（ES Epic 全体の優先度は ADR-0018 のとおり Proposed）/ 日付: 2026-12-17

## 決定
- `DomainC.DataDecider S C E Ev`（任意の Lean 型）と、汎用定理（カーネルで検査）を用意した。
  - `replay_append`
  - `Valid` 履歴と `replay_safe`
  - `Projection.run_append`
  - `upcast_replay`（evolve が upcast と可換なら、upcast した履歴の replay は元の replay の写像）
- データ付き Decider のエントリでは、これらを `generic.dataDecider.*` として必須の義務にする。
- 例題 **Bank**: 残高は `Int` で、「残高 ≥ 0」は**自明でない不変条件**。
  - `step_preserves` と `replay_nonneg`（正当な履歴はすべて非負の残高に replay される）
  - 凍結時の拒否、replay の合成
- イベントとコマンドは「種別 enum + 金額」のレコードで表す。payload 付きのコンストラクタの `match` は lowering していないため（ADR-0013）。
- **E08 Projection**: 入金の合計（`totalDeposited`）を、イベント列の `foldl` として定義した。連結に対する性質を証明した。Query 側の永続化・検索は対象外。
- **E07 スキーマの進化**:
  - エントリは、イベントスキーマの版の列（`eventSchemas`）と、隣り合う版の間の upcast の互換性定理（`upcasts`。例: `upcast_compatible : replayV2 (h.map upcast) = replay h`）を登録する。
  - 定理の数が合わなければ `E_SCHEMA`。定理は義務 `schema.upcast.*` として監査する。
  - 生成時、manifest に最新スキーマの `{version, type, sha256(IR 型)}` を記録する。前回と比べて、**同じ版でスキーマが変わった場合**と**版が下がった場合**は、互換性のない変更として拒否する（終了コード 1）。

## 検証
E2E（両 TS バックエンドで fixture、手書きの受入、スキーマの変更・版の降格の拒否）、Go の単体テスト（CheckEventSchema）。

## 未証明・残課題
- Bank の lowering の翻訳検証は #71 で対応し、`--backend verified` で `model`・`ir`・`backend` が verified（`emission` は not_verified）。
- 不正な（`Valid` でない）履歴の replay を安全とは主張しない。

## 独立レビューを受けた改訂
- manifest には最新の版だけでなく、**すべての版**の `{version, type, sha256}` を記録する。前回の記録と比べて、スキーマの宣言をやめる、版を減らす、既存の版をその場で書き換える、のいずれも拒否する（追加だけを許す）。worker の報告を解釈できない場合はエラーにする。比較の基準は出力先ディレクトリごと。
