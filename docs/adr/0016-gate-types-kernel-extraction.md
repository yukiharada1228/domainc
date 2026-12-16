# ADR-0016: 生成 API のゲート型とカーネル簡約による抽出（#46 / D24）

- 状態: Accepted / 日付: 2026-12-16

## 文脈
P1 の独立レビュー指摘 #3: 監査は `.olean` に対して行う一方、状態機械の生成には worker バイナリに組み込まれた値を使っていた。両者が別のビルドに由来すると、監査していない意味論で生成されうる。

## 決定
- 状態機械の生成元を、監査と**同じ `.olean` 環境**に移した。`Machine.toData (Spec.machine c)` を `Lean.Kernel.whnf` で簡約し、文字列・Bool・リスト・組だけからなる `MachineData` として取り出す。カーネル簡約は定義だけを使う（`@[implemented_by]`/`@[extern]`/コンパイル済みコードを無視する）。メタレベルの拡張（`importModules` では読み込まれない）にも依存しない。
- その結果、`Entry.machine` は定数名だけを持ち、worker バイナリに組み込まれた Spec の値は生成に使わない。IR の経路は、もともと監査済み環境のカーネル定義から lowering している。
- 生成器は `VerifiedMachine` / `VerifiedIR` だけを受け取る。コンストラクタは `DomainC.Verification.Gate` の private で、`certify…`（義務が 1 件以上かつすべて `proved`、診断なし）を通らないと作れない。これは誤用を防ぐためのもので、義務の記録を捏造するコードへの防御ではない。
- `MachineData` は emit 前に構造を検証する（全組を 1 行ずつ網羅、遷移先・エラーが列挙内にある、初期状態が状態に含まれる）。
- 抽出は長さの上限（10 万行）付き。簡約に失敗した場合は `E_EXTRACT` で生成しない。

## 検証
- E2E: `implemented_by` でコンパイル済みコードを差し替えた fixture でも、抽出した表はカーネル定義に従う（成功 6 件、shipped→cancel は失敗）。この fixture の生成は監査で拒否される。
- 既存の golden（order.ts/order.mmd/manifest）とバイト単位で一致した。

## 残る信頼
Lean カーネルと、それを動かす worker・ライブラリ（`.olean` の読み込み）。`.olean` の改ざんは対象外。
