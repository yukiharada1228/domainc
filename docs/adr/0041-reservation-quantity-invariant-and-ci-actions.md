# ADR-0041: reservation の数量の不変条件、一意キーのリストの補題、CI の actions の更新

- 状態: Accepted（2026-12-22）
- 関連: #190（epic）、#191 / PR #194、#192 / PR #196、#193 / PR #195、ADR-0028（データ Decider）

## 1. reservation の仕様の変更（#191）

### 背景
`examples/reservation` の中心の性質「各 item の予約数 = 有効な予約（held / confirmed）の数量の合計」は、乱択テストでしか確かめていなかった。

### 決定
- 不変条件 `QtyInv` を仕様に加え、次の定理を証明して `domainc.toml` の `safety` に登録した: `step_full`、`replay_full`、`reserved_eq_active`、`active_within_stock`、`bookings_known`、`one_active_per_item`
- `no_oversell` の主張（`∀ i ∈ (replay h).items, i.reserved ≤ i.stock`）は変えず、証明を `reserved_eq_active` と `active_within_stock` からの系に変えた。旧来の `Inv`（`ItemsOk` を含む）と `step_preserves` / `replay_safe` は残す
- `no_double_booking`（hold の判定条件）は残す。`one_active_per_item`（到達可能な全状態の性質）とは主張が異なるため
- 乱択ウォークの等式チェックは残し、証明と二重に確認する

### 信頼境界
- 変わらない。新しい定理はすべて Lean で証明しており、axiom は Lean 標準のもの（propext・Quot.sound・Classical.choice）だけ。sorry・admit・native_decide・独自の axiom は使わない（公理監査の対象）
- 生成コードには影響しない（`ir_decls` は変えていない）。Go・Rust の出力と façade は従来どおり not_verified

## 2. 一意キーのリストの補題 `DomainC.KeyedList`（#192）

### 決定
- `compiler/DomainC/Model/KeyedList.lean` に、一意キーのリストの汎用補題（`eq_of_key`、`find?_key`、`keys_map`、`keys_update`、`forall_update`、`update_absent`、`update_split`、`nodup_snoc`）を加えた。`DomainC.Model.DataDecider` から import されるため、利用者は追加の import なしで使える
- approval と reservation の補題を、これを使う形に証明し直した（主張は変えない）

### 信頼境界
- 変わらない。Lean の標準ライブラリだけで証明した補題で、新しい axiom はない。外部依存（Mathlib など）は加えていない
- 利用者のドメインが使える名前空間 `DomainC.KeyedList` が増える。今後、名前や主張を変えるときは利用者の証明が壊れるため、互換性を ADR で扱う

## 3. CI の actions の更新（#193）

### 背景
GitHub Actions が Node.js 20 で動く action を非推奨にし、ログに警告が出ていた。

### 決定
- `actions/checkout` v4 → v7、`actions/setup-go` v5 → v7、`actions/setup-node` v4 → v7。いずれも `action.yml` が `using: node24`
- 入力は変えない: `persist-credentials: false`、Go は `go-version: "1.26.4"` 固定・`cache: false`、Node は `node-version: "24"`（npm のキャッシュは使わない）
- タグはこれまでどおりメジャーバージョンで指定する（コミット SHA への固定は、この変更の範囲外）

### 影響と確認
- v7 までの主な breaking change（setup-go の toolchain の選び方、setup-node のキャッシュの自動有効化）は、Go のバージョン固定と packageManager フィールドがないことから、影響しないと判断した
- PR #195 の CI（ubuntu-latest・macos-latest）が success になり、ログに Node.js 20 の警告が 0 件であることを確認した
- 外部依存（GitHub が提供する action）の更新であり、secret の使用や権限（`permissions: contents: read`）は変えていない
