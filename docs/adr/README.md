# Architecture Decision Records

| ADR | タイトル | 状態 |
|---|---|---|
| [0001](0001-independent-oss.md) | 独立OSS・フレームワーク非依存 | Accepted（ライセンスは所有者承認待ち） |
| [0002](0002-lean-owns-semantics.md) | Lean 4が意味論・証明・生成を担当 | Accepted |
| [0003](0003-go-thin-shell.md) | Goは薄いCLI shell | Accepted |
| [0004](0004-ir-staging.md) | 型付きIRの段階導入（P1は有限列挙） | Accepted |
| [0005](0005-proof-trust-boundary.md) | 証明の信頼境界と公理許可リスト | Accepted |
| [0006](0006-numeric-representation.md) | 数値表現 | Accepted（P2で実装） |
| [0007](0007-distribution.md) | 配布方式 | 一部Accepted（署名・チャネルはProposed） |
| [0008](0008-protocol-v1.md) | Worker protocol v1 と終了コード | Accepted |
| [0009](0009-order-approved-cancel.md) | Order仕様の矛盾解消（approved→cancel） | Accepted（所有者確認待ち） |
| [0010](0010-toolchain-pins.md) | ツールチェーンの固定 | Accepted |
| [0011](0011-ts-enum-encoding.md) | 列挙のTypeScript表現 | Accepted |
| [0012](0012-typed-ir.md) | 型付きIR | Accepted |
| [0013](0013-frontend-lowering.md) | 許可リスト方式のlowering | Accepted |
| [0014](0014-ir-typescript-backend.md) | IR TypeScriptバックエンドと値JSON | Accepted |
| [0015](0015-proof-gate-verify.md) | 証明ゲートとverify | Accepted |
| [0016](0016-gate-types-kernel-extraction.md) | ゲート型とカーネル簡約による抽出 | Accepted |
| [0017](0017-rule-dsl.md) | Rule DSLとイベント | Accepted |
| [0018](0018-decider-event-sourcing.md) | Deciderを正本とするイベントソーシング | Proposed |
| [0019](0019-bounded-exploration.md) | 有限到達可能性探索と反例 | Accepted |
| [0020](0020-testgen.md) | testgen | Accepted |
| [0021](0021-dx-config-doctor-init.md) | 設定ファイル・doctor・init | Accepted |
| [0022](0022-derive-finite-enum.md) | FiniteEnumの自動導出 | Accepted |
| [0023](0023-verified-backend.md) | 検証済みバックエンド | Accepted |
| [0024](0024-lowering-translation-validation.md) | loweringの翻訳検証と合成 | Accepted |
| [0025](0025-go-rust-backends.md) | Go・Rustバックエンド | Accepted |
| [0026](0026-sarif-diagnostics.md) | IDE連携（SARIF） | Accepted |
| [0027](0027-lists-and-folds.md) | リストと構造的な畳み込み | Accepted |
| [0028](0028-data-deciders.md) | データDecider・Projection・スキーマの進化 | Accepted |
| [0029](0029-abstract-graph.md) | 抽象状態グラフ | Accepted |
| [0030](0030-emission-verification-scope.md) | emission_verifiedの主張範囲 | Proposed |
| [0031](0031-nat-div-mod.md) | Nat の除算・剰余 | Accepted |
| [0032](0032-ts-api-facade.md) | TS の公開 API façade | Accepted |
| [0033](0033-project-side-domains.md) | プロジェクト側でのドメイン登録 | Accepted |
| [0034](0034-variants-and-matching.md) | variant とパターンマッチ | Accepted |
| [0035](0035-option-match-and-list-ops.md) | Option へのマッチとリスト操作の展開 | Accepted |
| [0036](0036-compositional-translation-validation.md) | 合成的な翻訳検証 | Accepted |
| [0037](0037-verified-facade-nat-type.md) | verified façade の Nat の型 | Accepted |
| [0038](0038-abstract-graph-labels-and-reached-states.md) | 抽象グラフのラベルと到達状態の探索 | Accepted |
| [0039](0039-locate-compiler-beside-executable.md) | インストールした CLI が隣のコンパイラを見つける | Accepted |
| [0040](0040-go-rust-facade.md) | Go / Rust の façade | Accepted |
| [0041](0041-reservation-quantity-invariant-and-ci-actions.md) | reservation の数量の不変条件、KeyedList、CI の actions | Accepted |
| [0042](0042-decide-ok-tactic.md) | step の証明の定型を展開するタクティク decide_ok | Accepted |
| [0043](0043-translation-validation-cache.md) | verified 生成の翻訳検証の結果のキャッシュ | Accepted |
| [0044](0044-ci-runner-not-acquired.md) | CI で runner 未割当による打ち切りをテストの失敗と区別する | Accepted |
| [0045](0045-faster-translation-validation.md) | キャッシュなしの翻訳検証を速くする | Accepted |
| [0046](0046-python-backend.md) | Python バックエンド（純粋関数と façade） | Accepted |
| [0047](0047-clean-architecture-layout.md) | 生成した純粋関数をクリーンアーキテクチャの構成に落とし込む | Accepted |
| [0048](0048-cqrs-query-side.md) | CQRS の Query 側（Read Model・Projection・クエリ）の生成 | Accepted |
| [0049](0049-runtime-model.md) | 生成するアプリケーションの実行規則のモデル化と証明 | Accepted |
| [0050](0050-runtime-conformance.md) | 実行規則のモデルと、生成した層の対応の検査 | Accepted |
| [0051](0051-runtime-faults.md) | 実行規則のモデルに、クラッシュと Read Model の消失を入れる | Accepted |
| [0052](0052-command-ids.md) | コマンド ID で、送り直されたコマンドを高々 1 回だけ適用する | Accepted |
| [0053](0053-read-models-and-delivery.md) | 複数の Read Model と、順序が入れ替わり重複する配信のモデル | Accepted |
| [0054](0054-non-atomic-writes.md) | 書き込みが「全部か無か」でないとき（1 手の途中の停止） | Accepted |
| [0055](0055-dispatcher.md) | 配信の層を生成する（イベントストアを読む Dispatcher） | Accepted |
| [0056](0056-adapter-conformance-kit.md) | 自分で書いたアダプタを、実行規則のモデルに照らして検査する道具 | Accepted |
| [0057](0057-sqlite-adapters.md) | SQLite のアダプタを生成する（最初の永続アダプタ） | Accepted |
| [0058](0058-read-model-rebuild.md) | Read Model を作り直す操作 | Accepted |
| [0059](0059-read-model-generations.md) | Read Model の世代番号（作り直しの前に読んだ処理の保存を拒否する） | Accepted |
| [0060](0060-e2e-dealing-by-duration.md) | e2e テストを、所要時間に基づいてプロセスへ配る | Accepted |
| [0061](0061-gmp-dynamic-link.md) | GMP を動的リンクにして、共有ライブラリをパッケージに同梱する | Accepted |
| [0062](0062-event-schema-migration.md) | イベントの形の移行（保存済みのイベントを、形が変わった仕様でどう読むか） | Accepted |
| [0063](0063-ci-gmp-cache.md) | CI で GMP のビルド結果をキャッシュする | Accepted |
| [0064](0064-ddd-trilemma-purity-first.md) | ドメインモデルの純粋性・完全性・性能のトリレンマに対する立場（純粋性を優先し、完全性は集約の範囲で保証する） | Accepted |
| [0065](0065-legacy-row-schemas.md) | 版の印のない行・版 2 の行のスキーマを決める | Proposed（方式は決定済み） |
| [0066](0066-saga-orchestrator-as-decider.md) | Saga の進行役を Decider として書く（判断は証明の範囲、配信は範囲の外） | Accepted |
| [0067](0067-saga-process-manager.md) | 複数の集約の連携（Saga）を、純粋なプロセスマネージャとしてモデル化し、生成する | Accepted |
