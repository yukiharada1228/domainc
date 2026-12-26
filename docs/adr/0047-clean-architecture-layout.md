# ADR-0047: 生成した純粋関数をクリーンアーキテクチャの構成に落とし込む（`--arch clean`）

- 状態: Proposed（2026-12-27。既定案で実装した。下の「所有者に求める判断」を参照）
- 関連: ADR-0018（Decider）、ADR-0028（データ付き Decider）、ADR-0032 / ADR-0046（façade）、ADR-0030（emission は not_verified）、ADR-0003（Go は薄い shell）
- 参考: nrslib/clarc-laravel-plugin（ユースケースごとに Controller・InputData・InputPort・Interactor・OutputPort・OutputData・Presenter・ViewModel をスキャフォールドする）

## 背景
domainc が生成するのは純粋関数（`decide` / `evolve` / `replay`）で、永続化・並行制御・入出力はアプリ側で書く（ADR-0018）。例のアプリ（`examples/*/app`）では、どれも同じ形のコードを手で書いていた: 履歴を読み、`replay` し、`decide` し、イベントを追記する。この部分は Decider のシグネチャだけで決まるので、機械的に生成できる。

## 決定
`domainc generate --arch clean` は、生成した純粋関数をドメイン層に置き、その外側の層を Decider のシグネチャから機械的に生成する。対象は TypeScript と Python（`--target typescript|python`）。フレームワーク・データベース・通信は対象外で、後から差し込める位置（ポートの実装、コントローラの手前）だけを用意する。

### 入力
エントリの IR の定義のうち、次の形のものを使う。なければ `E_ARCH` で拒否する。
- `decide : State → Command → Except Error (List Event)`
- `replay : List Event → State`

### ユースケースの切り方
コマンドの型の形で決める。
| コマンドの型 | ユースケース | 入力 |
|---|---|---|
| variant（データを持つコンストラクタ） | コンストラクタごとに 1 つ | そのコンストラクタのフィールド |
| enum のフィールド `kind` を持つレコード | `kind` の値ごとに 1 つ | `kind` 以外のフィールド |
| enum | 値ごとに 1 つ | なし |
| それ以外 | `execute` の 1 つ | コマンドそのもの |

入力には、集約の ID（文字列。既定の名前は `aggregateId`）が加わる。

### 層と生成物
依存は内側にだけ向く（domain ← application ← adapters ← main）。
| 層 | ファイル | 内容 |
|---|---|---|
| domain | `domain/<stem>` | 生成した純粋関数（`--arch` なしの出力と同じ内容。何にも依存しない） |
| application | `application/usecases/<ユースケース>` | InputData、InputPort、OutputData、OutputPort、Interactor |
| | `application/command_handler` | 全ユースケースに共通の手順（読む・replay・decide・追記）と OutputData の形 |
| | `application/ports/event_store` | イベントストアのポート（楽観的並行制御つき） |
| adapters | `adapters/controllers/<stem>_controller` | プレーンな JSON のリクエスト → InputData → InputPort |
| | `adapters/presenters/<stem>_presenter` | OutputData → ViewModel（プレーンな JSON） |
| | `adapters/gateways/in_memory_event_store` | メモリ上のイベントストア（テストと例のため） |
| | `adapters/plain_json`、`adapters/schema` | プレーンな JSON との変換と、型ごとの記述子 |
| main | `main` | Composition Root（`createController` / `create_controller`） |

- **Interactor**: InputData からコマンドを組み立て、共通の手順を呼び、結果を OutputPort に渡す。業務の規則は持たない。
- **OutputData**: 受理（イベント・新しい状態・版）、拒否（ドメインのエラー）、競合（期待した版と実際の版）のどれか。競合は例外ではなく値で返す。
- **Presenter**: リクエストごとに 1 つ作る。コントローラは、ユースケースをその Presenter に配線して呼び、ViewModel を返す。共有される可変の状態は持たない。
- **プレーンな JSON**（リクエストと ViewModel）: Nat / Int は 10 進の文字列（入力では安全な整数の数値も受け付ける）、enum は文字列、レコードはオブジェクト、variant はコンストラクタ名のタグを持つオブジェクト。形式は TypeScript と Python で同じ。イベントの保存形式ではない（保存には、ドメインのモジュールの `encode` / `decode`（ワイヤ形式）を使う）。
- **TypeScript は非同期**（ポートは `Promise` を返す）、**Python は同期**。フレームワークを選んでいない段階の既定で、変える場合はこの ADR を改訂する。
- **生成物はすべて再生成できる**（`Do not edit`）。利用者は、ポートを実装するアダプタと、コントローラを呼ぶ通信の層を、生成物の外に書く。コマンドを削除して再生成すると、そのユースケースのファイルも削除する（同じ構成・同じ target の manifest が列挙しているファイルに限る）。

### 実装の配置
- 生成は Lean の worker で行う（`DomainC/Backend/CleanArch.lean`）。型の情報が要るためで、Go の CLI は従来どおり検査と公開だけを行う（ADR-0003）。
- 成果物がサブディレクトリを持つ。成果物の名前は「平坦なファイル名だけ」という規則だったので、次のように緩める。
  - サブディレクトリを認めるのは、`--arch` を指定した生成だけ。それ以外の出力は、従来どおり平坦な名前だけを受け付ける。
  - 公開の前に、成果物までのディレクトリのどれかがシンボリックリンクまたは通常のファイルであれば拒否する。
  - 隠しファイル・`..`・絶対パス・深すぎるパスは拒否する。
- プロトコル: `generate` の params に `arch`（`"clean"`）を追加した。manifest に `arch` を追加した（指定しなければ出力しない）。

## 検証済みの範囲
- 生成するのは配線のコードで、業務の規則を含まない。façade と同じく **not_verified**（ADR-0030）。証明が保証するのは従来どおりモデル（と、`--backend verified` なら IR とバックエンド）で、この ADR はその範囲を変えない。
- e2e `TestCleanArchitecture`（Subscription: `kind` を持つレコードのコマンド。Approval: variant のコマンド、プロジェクト側のドメイン）:
  - TypeScript（default / verified の両 backend）が strict な `tsc` を通る。
  - 同じシナリオをコントローラ経由で実行し、TypeScript（両 backend）と Python の ViewModel が、記録した期待値と一致する。シナリオは、受理・拒否・競合・不正なリクエストを含む。
  - import が依存の向きを守っている（層ごとに検査する。検査そのものが違反を検出することも `TestDependencyRuleChecker` で確かめる）。
  - 再生成で manifest が変わらない。
- e2e `TestCleanArchitectureRefusals`: Decider のないエントリ、有限状態機械、対応していない target、未知の構成を拒否し、何も書き出さない。
- Go の unit テスト: サブディレクトリの公開、手書きのファイルを上書きしないこと、古いユースケースのファイルの削除、シンボリックリンクのディレクトリの拒否、失敗時のロールバック。

## 所有者に求める判断
- 成果物のサブディレクトリを認めること（上の条件つき）。「平坦な名前だけ」は安全のための規則だったので、緩める範囲を確認してほしい。
- フラグの名前（`--arch clean`）と、ディレクトリ・ファイルの名前。
- Python を同期、TypeScript を非同期とする既定。
- 参照系のユースケース（状態の取得など）は生成していない。Projection（ADR-0028）からの生成と合わせて、後で扱う。

## 対象外（後回し）
- Web フレームワーク、データベースのアダプタ、クラウドのリソース。
- Go / Rust の構成。
- 有限状態機械（`machine`）のエントリ。
