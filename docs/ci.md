# CI の結果の読み方

CI（`.github/workflows/ci.yml`）は、Ubuntu と macOS で `scripts/check.sh` を実行します。macOS のジョブは、runner が割り当てられないまま約 15 分で打ち切られることがあります（ADR-0044）。打ち切られたジョブは、テストを 1 つも実行していません。

## まず commit status `ci/runner` を見る
ci の完了後に、workflow `ci-runner` がジョブを分類し、commit status `ci/runner` を付けます。

| 状態 | 意味 | すること |
|---|---|---|
| success | すべてのジョブが実行され、pass した | なし |
| failure（`tests failed: …`） | テストが失敗した | ログを読んで直す。再実行しない |
| error（`tests NOT run; no runner assigned: …`） | runner が割り当てられず、テストが実行されていない | 自動の再実行を待つ（下） |
| error（`cancelled: …`） | fail-fast や手動で取り消され、テストが実行されていない | 原因になったジョブ（多くは別の OS の失敗）を見る |

`ci-runner` の run の job summary に、ジョブごとの分類が出ます。

## 自動の再実行
失敗・取り消しのジョブがすべて runner 未割当のときだけ、`ci-runner` が失敗したジョブを再実行します。上限は attempt 3 までです。テストの失敗が 1 つでもあれば、再実行しません。

上限に達しても runner が割り当てられないときは、手で確認します。
1. ジョブの annotation に「The job was not acquired by Runner of type hosted even after multiple attempts」があること、ステップが 1 つも実行されていないことを確かめる
2. PR に、打ち切られた run と annotation を書いてから、そのジョブだけ再実行する

```sh
gh run view <run-id>                  # annotation を確認する
gh run rerun <run-id> --failed        # 失敗・取り消しのジョブだけ再実行する
```

テストが失敗した run を、通るまで再実行しないでください。

## 判定を手元で確かめる
```sh
scripts/ci-outcome.sh collect <run-id> <attempt> > doc.json   # gh で取得する
scripts/ci-outcome.sh classify < doc.json
scripts/ci-outcome.sh decide <attempt> 3 < doc.json
```
