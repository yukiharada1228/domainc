# 変更履歴

## 0.2.0

### 新しい機能
- **イベントをスキーマと一緒に保存し、古いスキーマのイベントは upcast で読む**（#310、ADR-0062）: `generate --arch clean` の層は、イベントを版 3（`{"v": 3, "schema": <番号>, "event": …}`）で保存する。`event_schemas` に版を加え、upcast の定理を `upcasts` に登録すると、古い版で保存したイベントを新しい型に読み替えて読む。
- **イベントスキーマの指紋を記録し、合わない層を拒否する**（#315）: 生成した SQLite のストアは、開いたときにイベントスキーマの指紋（`domainc-manifest.json` の `eventSchemas[].sha256`）を記録し、型の変わった版を持つ層を拒否する。アダプタの検査（`eventSchemas.fingerprints`）も加えた。
- **upcast しても正しい履歴が正しいことの証明**（#318）: 任意の `upcast_validity` に「古い仕様で正当な履歴を読み替えると、新しい仕様で正当」の定理を登録すると、`verify` が義務 `schema.upcastValid.<定理>` として監査する。汎用の定理 `DomainC.DataDecider.upcast_valid_of_commute` を使える。
- **保存済みのイベントが読めることの確認**（#323）: 生成した層の `checkStoredEvents`（Python は `check_stored_events`）が、保存済みのイベントをこの層の読み方ですべて読み、読めない集約を返す。新しい版の層を動かす前に使う。
- **警告**: `upcasts` があって `upcast_validity` がないと `W_UPCAST_VALIDITY_MISSING`（#318）。データ decider で `generate --arch clean` をするのに `event_schemas` がないと `W_EVENT_SCHEMAS_MISSING`（#327）。どちらもエラーではない。
- ガイドに、集約の境界と、集約をまたぐ規則の書き方を加えた（#326、ADR-0064）。

### 修正
- `doctor` が、elan が toolchain を初めて取得するときも、lean と lake の行に版を表示する（#329）。

### 0.1.0 から移るとき
次は、0.1.0 と 0.2.0 のパッケージで、同じプロジェクトを動かして確かめた。
- **upcast の定理の主張には `List.map f`（`f : 版 i の型 → 版 i+1 の型`）が要る。** ない定理を `upcasts` に登録すると、0.1.0 では通った `generate --arch clean` が `E_SCHEMA` で拒否される（`check` と `verify` は通る）。upcast の関数は、この `f` から取り出す。
- **0.1.0 の層が書いたデータベースファイルは、0.2.0 の層でそのまま読めて、追記もできる。** 層を 0.2.0 で生成し直す。
- **0.2.0 の層が一度でも書き込んだファイルは、0.1.0 の層では読めない。** 0.1.0 の層は「a stored event has a version or shape this layer does not know」で止まる。0.1.0 に戻すつもりがあるなら、切り替える前にファイルのコピーを残す。
- 0.1.0 で通っていたプロジェクトに、上の 2 つの警告が出ることがある。生成は止まらない。

## 0.1.0
最初のリリース（P0/P1、有限状態の垂直スライス）。
