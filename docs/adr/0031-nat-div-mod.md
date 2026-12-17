# ADR-0031: IR に Nat の除算・剰余を追加する（#81）

- 状態: Accepted
- 日付: 2026-12-17

## 文脈
実ドメイン検証（#78、サブスクリプション課金）で、日割り返金「月額 × 残日数 / 期間日数」を書けなかった。IR に除算がないため。回避策（繰り返し減算など）は取らない。

## 決定
- IR に `natDiv` / `natMod` を追加する。意味は Lean の `Nat` と同じで全域: `x / 0 = 0`、`x % 0 = x`（切り捨て）。
- lowering の許可リストには `HDiv.hDiv` / `HMod.hMod` の **Nat インスタンス（`Nat.instDiv` / `Nat.instMod`）だけ**を追加する。Int の除算は、floor・切り捨て・Euclid の規約が言語ごとに違うため、引き続き拒否する（テストあり）。
- verified backend: `JOp2.natDiv` / `natMod` のモデルは、JS の BigInt（切り捨て、0n で例外）に 0 ガードを付けた補助関数 `natDiv` / `natMod` に合わせる（`b = 0 → 0 / a`、それ以外は `Int.tdiv` / `Int.tmod`）。`compile_correct` は `Int.ofNat_tdiv` / `Int.ofNat_tmod` で拡張した。新しい公理はない。
- default TS / Go（`big.Int` の `Quo` / `Rem` + 0 ガード）/ Rust（同梱の BigInt に 2 進の長除算を追加）にも、同じ全域の意味で出力する。

## 検証
- `binJ_correct` / `compile_correct`（カーネル検査、公理監査）
- 翻訳検証の fixture（`Tests/Fixtures/DivMod.lean`: `prorate`・`leftover`）と、除算・剰余を取り違えた変異体が拒否されること
- lowering テスト（0 除算を含む）と、IR 評価器 → TS / verified TS / Go / Rust の差分テスト（0 除算、2^64・2^128 を超える値を含む）

## 信頼境界
変更なし。補助関数 `natDiv` / `natMod` の印字と JS エンジンは、emission として引き続き `not_verified`（ADR-0030）。
