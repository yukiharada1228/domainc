# ADR-0044: CI で runner 未割当による打ち切りをテストの失敗と区別する

- 状態: Accepted（2026-12-26。#221 で自動再実行を実装）
- 関連: #219（epic）、#220、#221、ADR-0041（CI の actions）、ADR-0043 の追記（CI でキャッシュを使わない）

## 背景
CI（`.github/workflows/ci.yml`）は Ubuntu と macOS の 2 つのジョブで `scripts/check.sh` を実行する。macOS のジョブは、runner が割り当てられないまま約 15 分で打ち切られることが多い。

直近 30 日（2026-11-26 〜 2026-12-26）の macOS ジョブ 258 件の内訳は次のとおり（attempt ごとに数えた）。

| 結果 | 件数 |
|---|---|
| 成功 | 170 |
| runner 未割当で打ち切り | 81（31%） |
| テストの失敗 | 2 |
| fail-fast による取り消し（Ubuntu の失敗で） | 1 |
| 手動の取り消し | 3 |
| 実行中 | 1 |

成功したジョブの待ち時間（作成から開始まで）は中央値 4 秒（最大 607 秒）、実行時間は中央値 12.3 分（最大 22.0 分）。

GitHub の画面では、打ち切りもテストの失敗も同じ赤い × に見える。develop の #214・#216・#218 のマージ後の CI は 3 回ともこれで失敗になったが、テストは一度も実行されていなかった。

### 打ち切りの見分け方（実際の run で確認）
runner が割り当てられなかったジョブには、次の 4 つの特徴がすべてそろっている。
- 結論が `cancelled`
- `runner_name` が空
- ステップが 0 個
- annotation「The job was not acquired by Runner of type hosted even after multiple attempts」

どれか 1 つだけでは判定できない。
- 「Due to capacity constraints …」という notice は、テストが失敗したジョブ（run 49796962548）にも付いている
- ステップが 0 個の `cancelled` には、fail-fast による取り消し（run 49840365453）もある。この場合、annotation は「The strategy configuration was canceled because "check.ubuntu-latest" failed」である

## 検討した案
| 案 | テストの失敗を隠さない | macOS でしか出ない不具合を見逃さない | 待ち時間 | 費用・secret |
|---|---|---|---|---|
| a. 打ち切りのときだけ自動で再実行する | 4 つの条件で判定すれば満たす | 満たす（最終的に macOS が実行される） | 打ち切り 1 回につき約 15 分増える | 増えるのは再実行分だけ。`github.token` で足りる |
| b. macOS を develop への push と手動実行だけにする | 満たす | PR の段階では見逃す。#216 の TestStaleBuildRefused は PR の macOS で見つかった | PR は速くなる | 減る |
| c. 打ち切りを「未実行」として区別して表示する | 満たす | 表示だけでは、テストが実行されない状態が残る | 変わらない | `github.token` で足りる |
| d. timeout や concurrency を見直す | — | — | 打ち切りまでの約 15 分は GitHub 側の待ちで、ジョブの `timeout-minutes` では変わらない（開始前なので効かない） | concurrency の cancel-in-progress を入れると、ステップ 0 の `cancelled` が増え、判定が紛らわしくなる |

## 決定
c と a を組み合わせる。b と d は採らない。

- **c（#220）:** workflow `ci-runner`（`workflow_run`、ci の完了後）が `scripts/ci-outcome.sh` でジョブを分類する。結果は、commit status `ci/runner` と job summary に出す。
  - `success`: すべてのジョブが実行され、pass した
  - `failure`: テストが失敗した（`tests failed: <ジョブ名>`）
  - `error`: テストが実行されていないジョブがある（`tests NOT run; no runner assigned: <ジョブ名>`、または `cancelled: <ジョブ名>`）
- **a（#221）:** 失敗・取り消しのジョブがすべて runner 未割当のときだけ、`gh run rerun --failed` で再実行する。上限は attempt 3 まで（再実行は最大 2 回）。テストの失敗、fail-fast、手動の取り消しが 1 つでもあれば、再実行しない。

### 判定の規則（`scripts/ci-outcome.sh`）
- `not_acquired`: 上の 4 つの条件がすべてそろうとき
- `test_failure`: 結論が `failure` または `timed_out`
- `cancelled`: それ以外の `cancelled`
- 再実行するかどうかは `decide ATTEMPT MAX` が決める。`success` と `skipped` 以外のジョブがすべて `not_acquired` で、ATTEMPT < MAX のときだけ `rerun` を出す

テスト（`scripts/ci-outcome-test.sh`、check.sh から実行）は、実際の run から `collect` で記録した入力（`scripts/testdata/ci-outcome/`）を使う。さらに、4 つの条件のどれか 1 つが欠けると `not_acquired` にならないこと、テストの失敗と同時に起きた打ち切りは再実行しないことを、記録した入力から合成した入力で確かめる。

### 信頼境界
- `workflow_run` の workflow は、既定ブランチ（develop）にある workflow とスクリプトで動く。テスト対象のコードを checkout も実行もしない。そのため、PR のコードが `statuses: write` や `actions: write` の権限を使うことはない
- 使うのは自動で発行される `github.token` だけで、リポジトリの secret は使わない。権限は `contents: read`、`checks: read`（annotation）、`statuses: write`、`actions: write`（再実行。#221）に限る
- 新しい外部 Action は足さない。`actions/checkout@v7` は ci と同じもの。`gh` と `jq` は runner に入っているものを使う

### 結果として
- `ci` のジョブ、OS、テストは減らさない。`ci` が失敗した事実はそのまま残る（再実行は新しい attempt になる）
- `workflow_run` の workflow は既定ブランチにあるものだけが動くので、この PR の中では実行されない。動作は、develop にマージした後の run で確かめる
- `ci/runner` は情報の表示で、branch protection の必須チェックにはしない

## 追記（#313）：macOS を別の workflow にし、再実行の上限を 5 にする
- **経緯：** 直近 30 回の ci の run（macOS のジョブ）を集計した。
  - 1 回目の試行で runner が割り当てられなかった run：18/30
  - attempt 3 でも割り当てられず、手で再実行することになった run：6/30
  - 割り当てられた回の待ち：平均 280 秒で、5 分ちょうど・10 分ちょうどが多い
  - 打ち切り（約 15 分）は GitHub が決めていて、こちらからは短くできない。一方、ci-runner は workflow 全体の完了で動くので、macOS が打ち切られても、Ubuntu のジョブが終わるまで再実行が始まらなかった（例：run 52313610655 は 17 分、run 52356418945 は 9 分待った）。
- **決定：**
  1. macOS のジョブを、別の workflow `ci-macos`（`.github/workflows/ci-macos.yml`）にする。手順は、両方から呼ぶ再利用 workflow `.github/workflows/check.yml`（`workflow_call`）にまとめる。ci-runner は `ci` と `ci-macos` の両方の完了で動くので、macOS の打ち切りの直後に再実行が始まる。
  2. commit status は workflow ごとに付ける。Ubuntu は `ci/runner`、macOS は `ci/runner-macos`。
  3. 再実行の上限を attempt 3 から 5 にする。打ち切られた試行はステップを 1 つも実行しておらず、runner の時間も使わない。
- **判定の規則は変えない：** 4 つの条件がすべてそろったときだけ未割当とし、テストの失敗・fail-fast・手動の取り消しは再実行しない。`scripts/ci-outcome-test.sh` に、次の負のテストを足した。
  - 上限 5 でも、テストの失敗・fail-fast・手動の取り消しは再実行しない（attempt 1 と 4）
  - timed_out はテストの失敗で、未割当の文があっても再実行しない
  - macOS だけ・Ubuntu だけの run（workflow を分けた後の形）でも、同じ判定になる
- **fail-fast：** OS が別の workflow になったので、Ubuntu が失敗しても macOS は取り消されない（その逆も同じ）。
