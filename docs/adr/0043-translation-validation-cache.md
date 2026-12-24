# ADR-0043: verified 生成の翻訳検証の結果のキャッシュ

- 状態: Accepted（2026-12-24）
- 関連: #210（epic）、#211、ADR-0008（staging と公開）、ADR-0033（プロジェクト側のドメイン）、D17（翻訳検証）

## 背景
`domainc generate --backend verified` は毎回すべての段階を実行する。reservation（develop e925a3d、`--timings`）では、CLI 全体 37.1 秒の内訳が次のとおり。
- プロジェクトのビルド（仕様の elaborate とカーネル検査）: 約 8 秒
- worker: 29.3 秒。うち翻訳検証 22.2 秒、lowering と emission 4.2 秒、model gate（読み込みと公理監査）0.6 秒、compile_correct の監査 0.5 秒

翻訳検証は、lowering した IR と Lean の定義の一致を示す定理（`tv_i` / `e2e_i`）の Lean ソース（検証ソース）を生成し、elaborate して公理監査する。仕様もコンパイラも変わらなければ、毎回同じソースを同じ環境で検査し直していることになる。

## 決定

### キャッシュする範囲
キャッシュするのは、翻訳検証の成功だけ。保存するのは、成功した検証ソースの全文。次の処理は、キャッシュに当たっても毎回行う。
- プロジェクトのビルド: 仕様の elaborate とカーネル検査。ビルドディレクトリは毎回作り直す（ADR-0033）
- model gate: 登録された定理の存在と公理監査（`sorry` はここで拒否される）
- compile_correct の公理監査
- lowering と emission
- emit した IR と検証した IR の一致の確認（review B4）

省くのは、検証ソースの elaborate（`tv_i` / `e2e_i` のカーネル検査）と、その公理監査だけ。そのため、キャッシュに当たったときの `ir.translation_validation` の主張は、次の 2 つに基づく。
- 同じ鍵の入力のもとで、過去に同じ検証ソースのカーネル検査と公理監査が成功したこと
- 鍵が、その結果を決める入力をすべて含むこと（下記）

### 鍵
`sha256` で、各要素にラベルと長さを付けて連結する。要素は次のとおり。
- キャッシュ形式の版（`tvcache.FormatVersion`）とプロトコルの版
- 実行中の `domainc` のバイナリの sha256
- worker のバイナリの sha256
- コンパイラの `.lake/build/lib/lean` 以下のすべての `.olean`（相対パスと中身）の sha256。`DomainC` のライブラリ、組み込みのドメイン、公理の許可リスト（`DomainC.Verification.Audit.allowedAxioms`）を含む
- ツールチェーン: `lean-toolchain` の内容と `lean --version` の出力
- `domainc.toml` の全文（trust の設定を含む。コメントの変更でも当たらなくなる）
- `[[domain]]` に設定されたすべてのソースファイル（名前と中身）。ドメインは前に設定したドメインを import できるため、import の閉包を含むよう全部を入れる
- 要求の引数: method、entry、target、backend、strict、graphErrors（staging ディレクトリは含めない）

さらに worker は、生成し直した検証ソースが、保存された検証ソースと文字列として完全に一致するときだけ elaborate を省く。一致しなければ検証し直す。ハッシュの衝突や鍵の漏れがあっても、検査していないソースをキャッシュに当たったとして扱うことはない。

Lean の標準ライブラリ（`Init` / `Lean`）の `.olean` はハッシュしない。ツールチェーンの版で決まり、elan のツールチェーンは版ごとに不変であるため。

生成の途中で入力が変わる場合に備え、CLI は worker の実行後に鍵を計算し直す。前の鍵と違えば、公開を拒否する（「inputs … changed while it ran」）。

### プロトコル（版 1 のまま、省略可能なフィールドの追加）
- 要求の `params.tvCache`: `{}` または `{"source": <保存された検証ソース>}`。キャッシュが有効な `generate --backend verified` のときだけ送る
- 応答の `tvCache`: `{"status": "hit"}`、または `{"status": "miss", "source"?: <検証ソース>}`。`source` は翻訳検証が成功したときだけ付く
- CLI がエントリを書くのは、応答が `ok` で、`verification.ir == "verified"` で、`miss` に `source` があるときだけ

### 置き場所と権限
- `$DOMAINC_CACHE_DIR`。なければ `<ユーザーのキャッシュディレクトリ>/domainc/tv`（macOS は `~/Library/Caches`、Linux は `$XDG_CACHE_HOME` か `~/.cache`）
- ディレクトリは 0700 で作る。次の条件をすべて満たすときだけ使う
  - シンボリックリンクではなく、ディレクトリである
  - 本人が所有している
  - group と other が書けない
  
  満たさなければ警告して、キャッシュなしで検証する。Unix 以外では所有者を確かめられないため、使わない
- エントリは `<鍵>.json`（0600）。一時ファイルに書いてから rename で置き換える

### 壊れたエントリと改ざんされたエントリ
次のエントリは使わず、警告して検証し直す。成功すれば、正しいエントリで上書きする。
- JSON として読めない、または未知のフィールドがある
- 形式の版や鍵が合わない
- 保存された検証ソースの sha256 が合わない
- 通常のファイルでない（シンボリックリンクなど）

sha256 は破損を見つけるためのもので、秘密の鍵を使った署名ではない。キャッシュディレクトリに書ける者は、エントリを偽造できる。ただし偽造しても、主張できるのは「worker が今生成した検証ソースそのものが、過去に検査済み」ということだけで、別のソースを通すことはできない。キャッシュディレクトリは、本人だけが書ける場所として、domainc のインストール先や `~/.elan` と同じ程度に信頼する。共有された場所や他人が書ける場所に置かないこと。

### 利用者への表示と無効化
- stderr に次のどれかを出す。鍵はエントリのファイル名でもある
  - `translation validation: reused from cache (key …)`
  - `validated (cache miss, key …)`
  - `not reached (cache key …)`（gate などで翻訳検証まで進まなかったとき）
- `--timings` では `translation validation: reused from cache` が 0 ms の行として出る
- manifest は変えない。キャッシュの有無で、manifest と生成コードはバイト単位で同じ
- `--no-cache`: キャッシュを読まず、書かない
- `domainc cache clean`: キャッシュディレクトリの中の `<64 桁の 16 進>.json` と一時ファイルだけを消す。空になればディレクトリも消す。`$DOMAINC_CACHE_DIR` が別の場所を指していても、ほかのファイルは消さない

### テストとチェックのキャッシュ
- e2e は `TestMain` で、実行ごとに新しい空のキャッシュディレクトリを使う（利用者のキャッシュに触れない）
- `scripts/check.sh` は、実行ごとに新しい空のキャッシュディレクトリを `DOMAINC_CACHE_DIR` に設定する

## 検証
- 単体テスト（`internal/tvcache`）: 次のどれを変えても鍵が変わる
  - ソースの 1 文字、import 先のソース
  - domainc と worker のバイナリ
  - `.olean` の中身・追加・名前の変更
  - lean-toolchain、`lean --version`
  - toml の trust とコメント
  - backend、entry、graphErrors、プロトコルの版
  - ソースの名前と順番
  
  `.olean` 以外のファイルは鍵に影響しない。入力が欠ければ鍵を作らない。次のエントリを使わないことも確かめる: 切り詰め、検証ソースの書き換え、別の鍵、未知のフィールド、シンボリックリンク、group / world が書けるディレクトリ、シンボリックリンクのディレクトリ。`Clean` はエントリ以外を消さない
- e2e（`TestTVCache`、Limits を import する Tally の 2 ドメインのプロジェクト）:
  - 冷えた状態では miss、2 回目は hit。manifest と生成コードはバイト単位で同じ
  - `--no-cache` と `--backend default` はキャッシュを使わない
  - 次の変更はどれも miss で、戻すと hit する: entry のソースの 1 文字、import 先のソース、toml
  - trust を外すと、キャッシュがあっても何も実行しない
  - 切り詰め・チェックサムの不一致・別の鍵のエントリ・group が書けるディレクトリでは、警告して miss
  - チェックサムは正しいが検証ソースが違う偽のエントリでは、worker が比較して miss
  - `sorry` を入れた仕様は、正しい検証ソースのエントリをその鍵に置いても失敗し、manifest を書かない
  - `cache clean` はエントリ以外を残す

## 追記: 計測、ガイド、CI での扱い（#212）
- user-smoke は、自分専用の空のキャッシュを使う。approval と reservation のそれぞれで、次を確かめる
  - 冷えた状態の verified 生成が `validated (cache miss` になる
  - 続けて同じ生成をすると `reused from cache` になる
  - 2 回の出力ディレクトリが `diff -r` で一致する
  
  METRICS に `cold Xs [...] / warm Ys (cache hit, identical output)` を出す
- ガイドの「翻訳検証の結果のキャッシュ」に、挙動・無効化・信頼の前提・トラブルシュートを書いた
- **CI には入れない**（actions/cache を使わない）。理由は次のとおり
  1. CI のジョブは毎回コンパイラを `lake build` で作り直す。鍵に入る worker のバイナリと `.olean` が実行ごとに同じになる保証がなく、当たらないキャッシュを保存・復元するだけになる
  2. 鍵が一致しても、CI でキャッシュに当たれば、その PR の変更で翻訳検証が実際に通ることを CI 自身が確かめないことになる。CI は、検証の結果を毎回新しく出す場所にする
  3. actions/cache を使うと、ほかのブランチのジョブが保存したエントリを読み込む経路ができる。ADR-0043 は、キャッシュディレクトリを本人だけが書ける場所として信頼する前提に立っており、この前提が崩れる
  
  そのため CI と `scripts/check.sh` は、毎回新しい空のキャッシュを使う（#211）。CI の構成は変えていない。main には影響せず、secret も使わない。CI で効くのは、同じジョブの中で同じ入力を 2 回生成する場合だけ（user-smoke の温まった状態の確認、e2e の一部）
