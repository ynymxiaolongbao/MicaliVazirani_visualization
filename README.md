# Micali–Vazirani アルゴリズムの可視化

一般グラフの最大マッチングを求める Micali–Vazirani（MV）法の動きを、実際のグラフ上で 1 ステップずつ追えるブラウザアプリです。

**▶ アプリを開く：https://ynymxiaolongbao.github.io/MicaliVazirani_visualization/**

同じリポジトリに、Pap の non-returning A-path packing アルゴリズム（S-path パッキング）の可視化もあります。

**▶ アプリを開く：https://ynymxiaolongbao.github.io/MicaliVazirani_visualization/pap-a-path-packing/**（説明は [pap-a-path-packing/README.md](pap-a-path-packing/README.md)）

インストールは不要です。`index.html` 1 ファイルで動くので、ダウンロードしてブラウザで開くだけでも使えます（外部ライブラリやネットワーク接続は使いません）。

*An interactive, step-by-step visualizer of the Micali–Vazirani maximum matching algorithm for general graphs (UI in Japanese). Open `index.html` in any modern browser.*

## 何が見られるか

MV 法は、各フェーズで最短の増加路だけを探し、その長さの頂点素な増加路をまとめて使って増加させます（`O(m√n)`）。難しいのは奇閉路（花）の扱いで、このアプリはその部分を中心に表示します。

- **グラフ**：マッチング、petal（花）と bud、DDFS の左右の探索、見つかった増加路を元のグラフ上に重ねて表示します。頂点はドラッグで動かせます。
- **レベル構造**：各頂点を minlevel の高さに並べ、predecessor の DAG と、tenacity を付けた bridge を表示します。
- **解説**：各ステップで何が起きたかを日本語で説明します。DDFS の状態（state 0/1/2、vl・vr・DCV・barrier）、tenacity ごとの bridge の処理状況、petal の一覧も表示します。
- **用語と見方**：evenlevel / oddlevel、bridge と tenacity、DDFS、petal・bud・peak、経路の復元、topological erase の説明をアプリ内に載せています。

### 操作

| キー | 動作 |
| --- | --- |
| ← / → | 1 ステップ戻る / 進む |
| Space | 再生 / 停止 |
| PageUp / PageDown | 前 / 次の大きな区切り（フェーズ、petal 形成、増加など） |
| Home / End | 最初 / 最後 |

「DDFS・経路復元の細部」のチェックを外すと、細かいステップを省いて大まかな流れだけを追えます。

## 入力形式

例題を選ぶか、「グラフを入力」から自分のグラフを入れられます。

```
n m
u1 v1
...
um vm
k          ← 省略可：初期マッチングの辺数
a1 b1      ← 省略可：初期マッチングの辺
...
```

頂点番号は 0 以上 n 未満です。自己ループは無視し、多重辺は許容します。初期マッチングを与えるとその状態から始まるので、花を含む長い増加路を作りやすくなります。表示のため、n ≤ 60、m ≤ 400 に制限しています。ランダム生成もできます。

## 実装について

可視化の計算部分（`src/engine.js`）は、C++ の MV 実装（`20260404.cpp`）を、分岐ごとに同じ順序で JavaScript に移植したものです。各分岐で、その時点の状態（レベル、predecessor、bridge、DDFS、petal、削除された頂点など）を記録し、画面ではそれを再生しています。可視化用にアルゴリズムを単純化したり、別の実装に置き換えたりはしていません。

移植の正しさは、ランダムに生成したグラフで C++ 版と出力（選ばれた辺まで）を比べて確認しています。

```sh
g++ -std=c++17 -O2 20260404.cpp -o mv
node test/compare.js ./mv 3000
```

## ファイル構成

| パス | 内容 |
| --- | --- |
| `index.html` | 配布用。下の 3 ファイルを 1 つにまとめたもの |
| `src/engine.js` | MV 法の JS 移植とステップの記録 |
| `src/ui.js` | 描画と操作 |
| `src/template.html` | 画面のレイアウトとスタイル、用語の説明 |
| `build.py` | `src/` から `index.html` を作り直すスクリプト |
| `test/compare.js` | C++ 版との突き合わせテスト |

`src/` を編集したら `python3 build.py` を実行して `index.html` を作り直してください。

## 参考文献

- S. Micali and V. V. Vazirani, "An O(√|V|·|E|) algorithm for finding maximum matching in general graphs," FOCS 1980.
- V. V. Vazirani, [A Theory of Alternating Paths and Blossoms from the Perspective of Minimum Length](https://ics.uci.edu/~vazirani/Matching_paper.pdf).
