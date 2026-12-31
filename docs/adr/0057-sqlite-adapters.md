# ADR-0057: SQLite のアダプタを生成する（最初の永続アダプタ）

- 状態: Accepted
- 関連: ADR-0056（アダプタを検査する道具）、ADR-0054（書き込みは「全部か無か」という前提）、ADR-0052（コマンド ID）、ADR-0055（Dispatcher、`changesSince`）、ADR-0047 / ADR-0048（ポート）、ADR-0040（façade の JSON の変換）

## 背景
生成する層のストアは、メモリ上のものしかなかった。実行規則のモデルの前提（条件つきの書き込みが不可分、1 回の追記は全部か無か、保存したものは失われない）を、実物の永続化で満たせるか、また、検査の道具（ADR-0056）が実物のアダプタに使えるかを、確かめていなかった。

## 決定
### SQLite のゲートウェイを、`--arch clean` で生成する
| ファイル（TypeScript。Python は `.py`） | 中身 |
|---|---|
| `adapters/gateways/sqlite` | ゲートウェイが必要とする接続の形、表の定義、トランザクション |
| `adapters/gateways/sqlite_event_store` | `EventStore`（追記、コマンド ID、`changesSince`） |
| `adapters/gateways/sqlite_read_model_store` | `ReadModelStore`（Read Model があるとき） |
| `adapters/gateways/sqlite_checkpoint_store` | `CheckpointStore`（Read Model があるとき） |

`main` に、これらを組み立てる `sqliteStores(db)` / `sqlite_stores(connection)` を加える。既存の関数（`createController` など）と、ポートの形は変えない。

### 依存を増やさない
- **Python**: 標準ライブラリの `sqlite3` だけを使う。
- **TypeScript**: 生成物は SQLite のモジュールを import しない。ゲートウェイは、`exec` と `prepare(...).run / get / all` を持つものを受け取る（`SqliteDatabase`）。Node の `node:sqlite` の `DatabaseSync` がこの形をしている（`better-sqlite3` も同じ形）。接続を開くのは利用者のコードである。
  - これにより、生成物は Node の型定義なしで、strict の `tsc` を通る（これまでと同じ `tsconfig`）。
  - domainc のテストは `node:sqlite` を使う（CI の Node 24 に含まれる。追加の依存はない）。`node:sqlite` は Node の実験的な機能で、警告が出る。

### 表
TypeScript と Python で同じ定義にする。
- `domainc_events (aggregate_id, version, data)`。主キーは `(aggregate_id, version)`。`version` は 1 から。ストリームの版は行数である。
- `domainc_appends (sequence, aggregate_id, from_version, event_count, command_id)`。追記 1 回に 1 行。`sequence` は自動採番で、`changesSince` の通し番号になる。`(aggregate_id, command_id)` は一意。
- `domainc_read_models (name, aggregate_id, position, data)`。モデルと position を 1 行に持つ。
- `domainc_checkpoints (name, sequence)`。

### 要件の満たし方
| 要件 | 方法 |
|---|---|
| 追記は版が期待どおりのときだけ。確認と書き込みは不可分 | `BEGIN IMMEDIATE`（最初から書き込みのロックを取る）の中で、行数を数え、比べ、挿入する。主キーが二重の挿入を拒否する（二重の守り） |
| 1 回の追記のイベントとコマンド ID は、全部か無か | イベントの行、追記の行（コマンド ID つき）を、同じトランザクションで書く |
| 版 = イベントの件数 | 版は行数 |
| 保存したものは失われない | SQLite のジャーナル（既定の設定のまま） |
| 記録済みのコマンド ID は何も追記しない | 同じトランザクションの最初に、追記の行を調べる |
| `changesSince` で、あとから小さい番号が見えるようにならない | SQLite の書き手は同時に 1 つで、番号は書き込みのロックの中で採る。確定の順と番号の順が一致する |
| Read Model の保存は position が期待どおりのときだけ。モデルと position は一緒 | `BEGIN IMMEDIATE` の中で position を比べ、1 行を書き換える |

ほかの接続がロックを持っているあいだ、書き込みは待つ（接続の busy timeout）。時間切れは例外になり、何も書かれない。Python の `connect()` は 30 秒を設定する。TypeScript では、接続を開くときに利用者が設定する。

### 保存する形式
- **イベント**: fixture と同じ値の形式（ワイヤ形式）。ドメインのモジュールの `encodeEvent` / `decodeEvent`（`encode_event` / `decode_event`）を使う。`docs/guide.md` が保存用として指定している形式で、Go / Rust の生成物とも共通である。イベントの型に façade のコーデックがないときだけ、`adapters/schema` のプレーンな JSON を使う。
- **Read Model**: `adapters/schema` のプレーンな JSON。Read Model は名前のない型（たとえば `Int`）でもよく、型ごとのコーデックがあるとは限らない。Read Model はイベントから作り直せるので、形式が変わっても失うものはない。
- どちらも、ゲートウェイのコンストラクタに渡すコーデックで差し替えられる。

## 検証
e2e `TestSqliteAdapters`（Subscription・Tricky・Toggle。Read Model が 1・2・0 個）:
（注記: 重いテストを軽くするため（ADR-0060）、Tricky・Toggle の検査の道具と複数プロセスの検査は `TestSqliteAdaptersTrickyToggle` に、プロセスを途中で止める検査は `TestSqliteAdaptersCrashSubscriptionTypeScript`・`TestSqliteAdaptersCrashSubscriptionPython`・`TestSqliteAdaptersCrashToggle` に、それで検出する変異（`crash`・`crash-rebuild`）は `TestSqliteAdaptersCrashMutationsTypeScript`・`TestSqliteAdaptersCrashMutationsPython` に分けた。確かめる内容は同じである。）
- **検査の道具（ADR-0056）**: TypeScript・Python とも、全トレース（各 24 本・624 手、差分 0）と、外から行えるすべての検査に合格する。`reopen` を渡しているので、耐久性の検査と、別の接続からの同時の書き込みの検査も実行される。`skipped` は、検査できない 1 つ（壊れた Read Model の検出）と、Read Model がないときのチェックポイントだけである。
- **別プロセスからの同時の書き込み**（`tests/differential/sqlite_processes`）: 4 つのプロセスが、それぞれの接続で、生成したコントローラを通して、同じ集約に 30 個ずつコマンドを送る。
  - 保存されたイベントは、受理されたコマンドのイベントを版の順に並べたものに、ちょうど一致する（どのイベントも、ちょうど 1 つの受理されたコマンドが、その版のストリームに対して決めたもの）。
  - 追記の一覧の件数は、受理の件数に等しい。Read Model の position は、どのプロセスから見ても後退しない。追いついたあとの Read Model は、ストリームの Projection に等しい。
  - 4 つのプロセスが同じコマンド ID で送ったコマンドは、ちょうど 1 回だけ受理される。
  - Tricky と Toggle では、競合（`conflict`）が実際に起きていることも確かめる。
- **プロセスを途中で止める**（Subscription・Toggle）: 14 個のコマンドを順に送るプロセスを、**k 番目の SQL 文の直前で SIGKILL する**。これを、すべての k について行う（Subscription で TypeScript 86 か所、Python 89 か所）。
  - 止まったあとのデータベース: ストリームは、止まったときに処理していたコマンドが「適用された」か「されていない」かのどちらかの版にある。保存されたイベントは、止めなかった実行のイベント列の接頭辞である。どの追記も、すべてのイベントを持つ。Read Model は、ストリームより先に進んでおらず、あるコマンドの直後の接頭辞の Projection である。
  - 新しいプロセスが、処理中だったコマンドを同じコマンド ID で送り直して続けると、ストリーム・Read Model・記録されたコマンド ID が、止めなかった実行と一致する。送り直したコマンドは、適用済みなら `duplicate` になる。
  - コミットのあと、応答の前に止まった場合（適用済みだが、呼び出し側は知らない）が含まれることも確かめる。
- **変異**（Subscription。生成したゲートウェイを書き換える）が検出される。両言語で 5 組:
  - 版の確認をしない追記 → 道具の `eventStore.conditionalAppend`、および同時の書き込みのテスト
  - position の確認をしない保存 → 道具の `readModelStore.billing.conditionalSave`
  - コマンド ID を記録しない → 道具の `eventStore.commandIds`
  - トランザクションにしない → プロセスを途中で止めるテスト（イベントだけが残り、追記の行がない状態を検出する）
- 生成した TypeScript は strict の `tsc` を通る（Node の型定義なし）。生成した Python は `mypy --strict` を通る（手元での確認。CI には入れていない）。

## 主張の範囲
- **検査であって、証明ではない。** SQLite のゲートウェイは、ほかの層と同じく not_verified である。
- 「止める」は、プロセスの強制終了である。**電源断や OS のクラッシュは試していない**（SQLite の既定の `synchronous` 設定に頼っている）。SQLite そのものと、ファイルシステムは信頼している。
- 止める位置は SQL 文の境目である。1 つの SQL 文の実行の途中は、SQLite の原子性に頼っている。
- 同時の書き込みのテストは、4 プロセス・1 台の上での標本である。ネットワーク上のファイルシステムに置いたデータベースは対象外（SQLite のロックが働かないことがある）。
- TypeScript で書いたデータベースを Python で読むこと（またはその逆）は、表とイベントの形式が同じなので可能なはずだが、**試していない**。
- 保存の形式を読み戻せることは、トレースの再生（保存したものを読んで次の手を行う）で確かめているだけである。仕様を変えたあとの古いイベントの読み方（スキーマの移行）は扱っていない。
- `better-sqlite3` では試していない（形が合うことだけを根拠にしている）。

## 未決の事項
- SQLite のゲートウェイを、**常に**生成するか、オプション（たとえば `--store sqlite`）にするか。いまは常に生成する（依存を増やさないので、使わない利用者に害はないと考えた）。
- TypeScript で、接続を開く補助（busy timeout の設定を含む）を生成するか。生成すると、生成物が `node:sqlite` を import することになる。
- WAL モードを既定にするか（いまは SQLite の既定のまま）。
- 仕様を変えたときの、保存済みのイベントの移行。

## 対象外（後回し）
- ほかのデータベース（PostgreSQL など）。確定の順と番号の順が食い違いうるので、`changesSince` に別の工夫が要る。
- Read Model の作り直しの操作（ADR-0054 の未決事項。次に行う）。
