# ADR-0056: 自分で書いたアダプタを、実行規則のモデルに照らして検査する道具

- 状態: Accepted
- 関連: ADR-0050（モデルと生成した層の対応の検査。「道具を配布するか」「`testgen --runtime` を既定にするか」を未決にしていた）、ADR-0049 / ADR-0051〜0055（実行規則のモデル）、ADR-0054（アダプタへの要件）、ADR-0047（層の構成）

## 背景
実行規則のモデルの証明は、「ストアのアダプタが要件を満たすなら」という仮定の上にある。要件は `docs/guide.md` の表に文章で書いてあるだけだった。対応の検査（ADR-0050）は domainc のリポジトリのテスト用ハーネスで、対象は生成したメモリ上のストアだけだった。利用者がデータベースのアダプタを書いたとき、それが要件を満たすかを確かめる手段がなかった。

## 決定
### 道具を、生成物の一部として出す
`--arch clean` は、`conformance/adapter_conformance.ts`（Python は `conformance/adapter_conformance.py`）を生成する。

```ts
import { checkAdapters } from "./app/conformance/adapter_conformance.js";

const report = await checkAdapters(fixtures, () => ({ events: new MyEventStore(), ... }));
```

- **入力**: `domainc testgen --runtime` のトレース（読み込んだ JSON）と、「空のストア一式を新しく作る関数」（subject）。subject は、トレース 1 本ごと、検査 1 つごとに呼ぶ。
- **ストア一式（`StoreSet`）**: `events`（必須）、`readModels` と `clearReadModels`（Read Model があるドメインでは必須）、`checkpoints`・`reopen`・`close`（任意）。
- **出力**: `Report`。`ok`、トレースの本数・手数・差分の数、検査ごとの結果（`passed` / `failed` / `skipped` と理由）、人が読むための最初の差分。
- 引数なしの subject は、生成したメモリ上のストアである（`inMemory` / `in_memory`）。

### 置き場所: 層の外
`conformance/` は、どの層にも属さない。すべての層を import してよく、どの層からも import されない（依存の規則の検査に加えた）。実行時の依存は増えない（TypeScript は Node の API を使わない。Python は標準ライブラリの `json`・`threading`・`dataclasses` だけ）。

### 検査の中身
1. **トレースの再生**（`traces`）: ADR-0050 のハーネスにあった再生と代理を、そのまま道具に移した。各処理は、読み出しには自分の写しを返し、条件つきの書き込みは検査対象のストアに渡す代理を通して、生成した層（コントローラ、ユースケース、Projector、Dispatcher）を動かす。各手のあとのストアの中身を、モデルの期待値と照合する。
2. **要件ごとの直接の検査**: ストアを直接呼ぶ。保存するイベントと Read Model は、トレースから取る（ストアは中身を見ないので、何でもよい）。

| 検査 | 要件（guide の表の行） |
|---|---|
| `eventStore.allOrNothing` | 1 回の追記のイベントとコマンド ID は、全部が見えるか、何も見えないか（拒否された追記が何も残さないこと） |
| `eventStore.conditionalAppend` | 追記は版が期待どおりのときだけ。確認と書き込みは不可分（6 つの書き手が同時に追記して、受理は 1 つ） |
| `eventStore.versionCountsEvents` | 版は、イベントの件数に等しい |
| `eventStore.durable` | 保存したものは失われない（`reopen` があるときだけ） |
| `eventStore.commandIds` | コマンド ID は追記と一緒に記録し、記録済みの ID は何も追記しない。ID は集約ごと（ADR-0052） |
| `eventStore.changes` | `changesSince` は、受理された追記だけを、順に、増える番号で返す（ADR-0055） |
| `readModelStore.<名前>.conditionalSave` | 保存は position が期待どおりのときだけ。モデルと position は一緒（同時の保存で、受理は 1 つ） |
| `readModelStore.<名前>.durable` | 保存したスナップショットは失われない（`reopen` があるときだけ） |
| `readModelStore.<名前>.clear` | 空にできる（壊れた Read Model は、空のストアから作り直す） |
| `checkpointStore.roundTrip` | チェックポイントは、名前ごとに保存される |
| `readModelStore.damageDetected` | 壊れたら検出して作り直す — **検査できない**（常に `skipped`） |

3. **生成した層の検査**（`layers.*`）: トレースでは通れない経路。コマンド ID を記録できないストアをユースケースが拒否すること、Read Model のストアが失敗したときに Dispatcher がチェックポイントを進めないこと。

同時の書き込みは、TypeScript では `Promise.all`、Python ではスレッドで起こす。`reopen` があれば、書き手ごとに開き直したストア（別の接続）を使う。

### トレースに必要なもの
トレースはコマンド ID と Dispatcher を使う。`findCommand` のないイベントストア、Read Model があるのに `changesSince` のないイベントストアでは、トレースを再生せず、`traces` を `failed` にして理由を示す（黙って飛ばすと、何も検査していないのに `ok` になる）。直接の検査は、その場合も行う。

### `testgen --runtime` は、オプションのままにする
- `testgen` はすべてのエントリで使う。`--runtime` は Decider と `initial`・`evolve` が IR の定義にあるエントリでしか作れない（それ以外は `E_ARCH`）。既定にすると、`testgen` がエントリによって失敗するか、出力するファイルがエントリによって変わる。
- トレースは `--arch clean` の生成物を検査するときにだけ使う。使う人が明示する。
- 道具のほうは、`--arch clean` のたびに生成する（生成した層と版がずれないように）。トレースと生成物のエントリや Read Model が食い違えば、道具が例外で知らせる。

### ハーネス
`tests/differential/runtime_conformance.mjs` / `.py` は、生成した道具を呼ぶだけになった（引数で、subject のモジュールを差し替えられる）。domainc の CI が検査するものは、道具そのものである。

## 検証
e2e `TestRuntimeConformance`:
（注記: 重いテストを軽くするため（ADR-0060）、ドメインごとに分けた。Subscription（変異のすべて）は `TestRuntimeConformance`、Approval・Meter は `TestRuntimeConformanceApprovalMeter`、Tricky・Toggle と、実行時のトレースのないエントリの確認は `TestRuntimeConformanceTrickyToggle`。確かめる内容は同じである。）
- Subscription、Approval、Tricky、Toggle、Meter で、メモリ上のストアが TypeScript・Python とも全トレースに合格し（各 24 本・624 手）、検査の結果が期待どおりである（`reopen` のないメモリ上のストアでは、耐久性の検査だけが `skipped`）。
- 生成したコードを書き換える変異（ADR-0050〜0055 の 16 個）は、これまでと同じ条件で検出される。
- **要件を 1 つずつ破ったアダプタ**（`tests/differential/adapter_mutants.mjs` / `.py`。メモリ上のストアを包んで 1 か所だけ変える）が、その要件の検査で `failed` になる。両言語で同じ 16 組:

| 破った要件 | 変異 | 失敗する検査 |
|---|---|---|
| 全部か無か | 拒否された追記がコマンド ID を記録する / 最初の 1 件を残す | `eventStore.allOrNothing` |
| 確認と書き込みは不可分 | 版を確認してから、間を置いて書く | `eventStore.conditionalAppend` |
| 版 = 件数 | 版が追記の回数になっている | `eventStore.versionCountsEvents` |
| 失われない | 開き直すと空になる | `eventStore.durable`、`readModelStore.*.durable` |
| コマンド ID | 記録しない / 集約をまたいで記録する | `eventStore.commandIds` |
| 追記の一覧 | 拒否された追記も載せる / 指定した番号を含めて返す | `eventStore.changes` |
| 条件つきの保存 | 無条件に保存する / 確認してから間を置いて保存する / position をモデルと別に数える | `readModelStore.*.conditionalSave` |
| 空にできる | 空にしても残る | `readModelStore.*.clear` |
| チェックポイント | 名前を区別しない | `checkpointStore.roundTrip` |
| （トレースの前提） | コマンド ID のないストア | `traces`（再生しない、と報告する） |

- 「間を置いて書く」2 つの変異は、トレースには合格する（トレースは逐次なので）。直接の検査だけが検出する。このことも確かめている。
- `reopen` があるストアでは、耐久性の検査が実行されて合格する。
- 依存の規則: どの層も `conformance/` を import しない。

生成した Python は、道具を含めて `mypy --strict` を通る（手元での確認。CI には入れていない）。

## 主張の範囲
- **検査であって、証明ではない。** 合格は、アダプタが要件を満たすことを保証しない。
- 道具が**検出できない**もの:
  - **書き込みの途中で処理が止まったとき**の「全部か無か」（表の 1 行目の後半）。外からは、止めることができない。プロセスを実際に止める検査は、アダプタごとに書く（SQLite のアダプタで行う予定）。
  - **壊れた Read Model の検出**（表の最後の行）。何が「壊れた」かは、アダプタの保存の形式による。
  - **`changesSince` の「あとから小さい番号が見えるようにならない」**こと。並行するトランザクションの確定の順による。1 つの接続からは起こせない。
  - 耐久性は、`reopen` で見える範囲だけ（電源断や fsync は見ない）。
- 同時の書き込みの検査は、6 つの書き手を 2 回ぶつけるだけである。競合の窓が狭い実装は、すり抜けることがある。
- トレースは標本である（ADR-0050 と同じ）。

## 未決の事項
- トレースを、`generate --arch clean` のときに一緒に出力する選択肢を持つか（いまは `testgen --runtime` を別に実行する）。
- 道具の結果を、manifest に記録するか（いまは、利用者のテストの中で使う）。

## 対象外（後回し）
- データベースのアダプタそのもの（SQLite を次に行う）。
- Read Model の作り直しの操作（ADR-0054 の未決事項）。
