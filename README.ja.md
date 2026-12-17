[English](README.md) · [日本語](README.ja.md)

# 弱 F 正則だが強 F 正則でない局所整域

**Claude Fable 5.2、ChatGPT-6 Pro、GPT-6.2 Astra、GPT-6.3 Astra、Tomoya Kobayashi** · 2026年12月14日 · 2026年12月17日改訂

[英語版 PDF · v3](english/f-regularity-en.pdf) · [英語版 TeX](english/main.tex) · [日本語版 PDF · v3](japanese/v3/f-regularity-ja.pdf) · [日本語版 TeX · v3](japanese/v3/main.tex) · [Lean での主定理](formalization/FRegularity/FRegPaperMain.lean#L235)

**弱 F 正則性は局所化で保たれるか。弱 F 正則なら強 F 正則か。**

Hochster の二つの問いに対する答えは、どちらも「いいえ」です。どの素標数でも、両方の反例を兼ねる環を構成できます。この環ではすべてのイデアルが自分自身の tight closure と一致します。ところが、一つの元 $t$ を逆にすると、ある具体的なイデアルの tight closure が大きくなります。差はちょうど1次元です。イデアルで割った商環の基底は $1,X,X^2$ ですが、代わりにその tight closure で割ると $X^2$ の類だけが消えます。

Williams の定理によると、F 有限な環で反例があり得る[最小の次元は4](english/introduction.tex#L32) です。2026年12月9日、Tomoya Kobayashi は ChatGPT-6 Pro に、弱 F 正則性と強 F 正則性が同値かどうかを決着させるよう依頼しました。ChatGPT-6 Pro が見つけた反例は、まさにその4次元の環でした。

この構成から、[Hochster の第2問〜第6問](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18)の正標数の場合と、[Brenner の問題 8.1〜8.3](https://arxiv.org/pdf/0901.3051v1#page=19)に否定的な答えが得られます。たとえば Hochster の第2問と Brenner の問題 8.1 は同じ問いです。以下では重複する定式化をまとめ、どの環で何が起きるかを整理しました。

**AI の利用について**　ChatGPT-6 Pro は[この対話](https://chatgpt.com/share/6b209aa3-e17c-83ec-9667-2e6fddfc0612)の中で定理 A の反例を発見しました。GPT-6.2 Astra と GPT-6.3 Astra が Lean 4 での証明の形式化と論文の執筆・改訂を担当しました。英語版の第3版では、Claude Fable 5.2 が構成を組み直しました。[第11節](english/ai-use.tex) に各著者の役割を、[付録 A](english/appendices.tex) に Lean で検証した範囲を記しています。専門家による査読はまだ受けていません。どの結果についても優先権は主張しません。先行する研究に同じ結果があれば、その功績は先行研究に帰属します。

> 日本語第3版は12月17日改訂の英語第3版の和訳です。節番号と定理番号は英語第3版と一致します。12月15日の日本語第2版は [PDF](japanese/f-regularity.pdf) と [TeX](japanese/f-regularity.tex) で読めます。

## 一つの元を逆にすると何が変わるか

素数 $p$ を任意に取ります。[定理 A](english/introduction.tex#L52)で構成する $R$ は、 $\mathbb F_p$ 上本質的有限型の4次元 Cohen–Macaulay 局所整域です。埋め込み次元は7で、F 有限かつ excellent です。イデアル $J$ の tight closure を $J^\ast$ と書くと、 $R$ ではすべての $J$ について $J^\ast=J$ が成り立ちます。これが**弱 F 正則性**です。

$R_t=R[1/t]$、 $K=\mathbb F_p(t)$ とおきます。[定理 B](english/introduction.tex#L88) では、[環の構成](english/introduction.tex#L65) に現れるイデアル $I=(a,b,c,X-Y,Y-Z)R$ について、局所化と tight closure の順序を入れ替えます。

$$
I^\ast R_t=IR_t\ \subsetneq\ (IR_t)^\ast=IR_t+X^2R_t.
$$

商環 $R_t/IR_t$ の $K$ 上の基底は $1,X,X^2$ です。 $R_t/(IR_t)^\ast$ への自然な写像の核は、 $X^2$ の類が張る $K$ 上の1次元部分空間です。 $R$ の高さ3の素イデアル $\mathfrak p$ で局所化しても同じことが起こります。

[違いは分母の払い方にあります。](english/introduction.tex#L103) 非零元 $\delta=abc$ を固定し、Frobenius 冪 $q=p^e$ ごとに、次の式を満たす最小の非負整数を $s_q$ とします。

$$
t^{s_q}\delta X^{2q}\in I^{[q]}.
$$

$R_t$ では $q$ ごとに異なる $t$ の冪を消せます。一方、 $R$ で固定した $t^hX^2$ に同じ $\delta$ を使って tight closure の条件を満たすには、十分大きなすべての $q$ で $s_q\le hq$ が必要です。ところが[命題 7.2](english/generic.tex#L259) によると、十分大きな $q$ に対して $s_q$ は $q^{3/2}$ の正の定数倍以上になります。

[では、なぜ $R$ ではすべてのイデアルが tight closure と一致するのでしょうか。](english/introduction.tex#L267) 証明では各 $M$ について $t^M$ を法として考えます。 $w\in J^\ast$ ならば、 $M$ ごとに Frobenius 冪と写像を選ぶことで $w\in J+t^MR$ が従います。あとは Krull の共通部分定理から $w\in J$ が得られます。

## どの問題に答えたか

[Brenner と Monsky（572頁）](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n1-p15-p.pdf#page=4)は、標数2で tight closure と局所化が可換でない例を与えたうえで、二つの制限を別々に考えました。今回の例では「もとの環のすべてのイデアルが tight closure で変わらない」と「逆にする元は一つだけ」を同時に満たしても、局所化と可換になりません。

### 局所環とその局所化 · [定理 C](english/introduction.tex#L134)

| 問いと出典 | 今回の例で起きること |
| --- | --- |
| 弱 F 正則性は局所化で保たれるか。[Hochster 第2問](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18)、[Hochster Open Question 6.7](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/TightClosureStrongFeg.pdf#page=12)、[Brenner 8.1](https://arxiv.org/pdf/0901.3051v1#page=19) | [定理 A・B](english/introduction.tex#L52) の $R$ は弱 F 正則ですが、 $R_t$ と $R_{\mathfrak p}$ はどちらも弱 F 正則性を失います。したがって $R$ は F 正則でもありません。 |
| 一つの元を逆にする操作と tight closure は可換か。[Brenner 8.2](https://arxiv.org/pdf/0901.3051v1#page=20) | [定理 7.1](english/generic.tex#L207) で両者の差を計算します。 $X^2$ の類が張る $K$ 上1次元の空間です。 |
| 弱 F 正則なら強 F 正則か。[Hochster 第4問](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18)、[Aberbach–Huneke–Polstra 予想 1.1](https://arxiv.org/pdf/2301.02202v2#page=1)、[Schwede–Tucker 予想 5.10](https://arxiv.org/pdf/1104.2000v2#page=17) | 通常の Frobenius 写像は分裂します。一方、[第1.2節](english/introduction.tex#L113) の固定した非零元 $\delta$ に対し、どの $e\ge 1$ でも $F_{\ast}^e\delta$ を $1$ に送る $R$ 線形写像 $F_{\ast}^e R\to R$ は存在しません。 |
| 弱 F 正則なら semi F 正則か。[Epstein 命題 4.20 の直前](https://arxiv.org/pdf/2206.11949v5#page=16) | 主開集合 $D(t)$ で弱 F 正則性が破れます。[系 7.4](english/generic.tex#L322) では、連接イデアル層の tight closure が準連接でなくなることも示します。 |
| finitistic test ideal と big test ideal は一致するか。[Schwede–Tucker 予想 5.14](https://arxiv.org/pdf/1104.2000v2#page=17) | [定理 8.1](english/sec-tests.tex#L43) により $\tau_{\mathrm{fg}}(R)=R$、 $\tau_b(R)=\mathfrak p$ です。 $t$ を逆にした環で計算すると両方とも $\mathfrak p R_t$ になります。 |
| F-signature を実現するイデアルの組はあるか。[Schwede–Tucker 問 8.37](https://arxiv.org/pdf/1104.2000v2#page=30) | 極大イデアルを根基とするイデアルのどの真の包含に対しても、正規化した Hilbert–Kunz 重複度の差は正です。[系 8.6](english/sec-tests.tex#L226) によると下限は $s(R)=0$ で、どの組でも達成されません。 |
| 局所環が splinter なら強 F 正則か。[Bhatt らの Remark 6.16 での見通し](https://arxiv.org/pdf/2012.15801v3#page=67) | $R$ の有限整域拡大はすべて $R$ 加群として分裂しますが、強 F 正則性は破れます。さらに [系 8.8](english/sec-tests.tex#L316) の3次元局所環 $R_{\mathfrak p}$ は splinter でありながら弱 F 正則性も満たしません。 |

**「F 正則なら強 F 正則か」については、この例からは結論できません。** F 正則性はすべての局所化で弱 F 正則であることを要求し、今回の $R$ はその仮定を満たさないためです。[第1.4節](english/introduction.tex#L243)で既知の肯定的な結果と比較しています。

### 完備化 · [定理 D](english/introduction.tex#L163)

$R$ の完備化を $T=\widehat R$、その極大イデアルを $\mathfrak n$ とします。 $T$ も弱 F 正則です。 $L=IT$ は準素イデアルで、 $\dim T/L=1$ です。

| 問いと出典 | 今回の例で起きること |
| --- | --- |
| $q$ によらない定数 $b$ を選んで、 $\mathfrak n^{bq}$ で局所コホモロジー $H^0_{\mathfrak n}(T/L^{[q]})$ を消せるか。[Hochster 第3問](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18) | [零化に必要な最小の指数](english/sec-completion.tex#L77) は、十分大きな $q$ に対し $q^{3/2}$ の正の定数倍以上になります。 |
| パラメータ系をうまく選べば、Koszul コホモロジーの核が安定する段を $q$ によらず選べるか。[Hochster 第5問](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18) | [どの標準イデアルとパラメータ系を選んでも](english/sec-completion.tex#L174)、[安定する段](english/sec-completion.tex#L233) は十分大きな $q$ に対して $\sqrt q$ の正の定数倍以上になります。 |
| Artin 加群の tight closure は有限生成部分加群を調べれば分かるか。[Lyubeznik–Smith 予想 8.1](https://sites.lsa.umich.edu/kesmith/wp-content/uploads/sites/1309/2024/07/finaltest.pdf#page=28) | [命題 9.4](english/sec-completion.tex#L113) で $D=T/L$ とおくと、 $D[1/t]/D$ では $X^2/t$ の非零な類が零部分加群の tight closure に入ります。どの有限生成部分加群でも零部分加群の tight closure は零です。 |
| 一組の $\mathfrak n$ 準素イデアルで F-signature や全次数の分裂数を実現できるか。[Polstra–Tucker 問 7.2・7.3](https://arxiv.org/pdf/1608.02678v2#page=30) | [系 9.2](english/sec-completion.tex#L53) で二つの等式がいずれも実現できないことを示します。 $s(T)=0$ ですが、真の包含をなす各組の Hilbert–Kunz 重複度の差は正です。 |

### 体上の有限生成代数 · [定理 E](english/introduction.tex#L195)

標数 $p$ の完全体 $k$ に対し、係数環を $k[t]$ に替えて同じ構成を行い、得られる環を $C$ とします。

| 問いと出典 | 今回の例で起きること |
| --- | --- |
| 弱 F 正則な点の集合は開集合か。[Hochster 第6問](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18) | ある直線上で弱 F 正則なのは[原点だけ](english/sec-affine.tex#L95) です。代数閉体上で閉点だけに限っても開集合になりません。 |
| 有限体上有限型の整域で tight closure と plus closure は一致するか。[Brenner 8.3](https://arxiv.org/pdf/0901.3051v1#page=20) | $k=\mathbb F_p$ とし、 $J=(a,b,c,X-Y,Y-Z)C[1/t]$ とおきます。[定理 10.3](english/sec-affine.tex#L139) により $X^2\in J^\ast\setminus J^+$ です。どの有限整域拡大でも $X^2$ は拡大イデアルに入りません。 |

**先行研究との関係**　[Hexagon 2611.00204v1 の定理 B・C](https://hexagonmath.org/pdf/2611.00204v1#page=2) にも、3次元の splinter の例と、テストイデアルが一致しない例があります。今回は剰余体が $\mathbb F_p$ である Cohen–Macaulay 環で $\tau_{\mathrm{fg}}(R)=R$ となる場合に不一致を示しました。局所コホモロジーの零化指数については、[Trung–Truong の定理 A(1)](https://arxiv.org/pdf/2611.12008v1#page=2) が標数2、商の次元が2の場合に線形の上界がない例を報告しています。今回の例は任意の素標数で商の次元が1です。

## 論文の各節に対応する Lean ファイル

[定理 A](english/introduction.tex#L52) に対応するのは [`FRegularity.PaperMain.closed_vertex_main`](formalization/FRegularity/FRegPaperMain.lean#L235) です。環、素イデアル、イデアル、元を共通に取って、主定理の各項を一つの定理にまとめています。

Lean ファイルの内訳は、数学的な結果と補題が249件、検査用が2件、[ライブラリの入口](formalization/FRegularity.lean) が1件です。[検証報告](verification/2026-12-14-f-regularity-fresh-replay.md) では、主定理の証明で使うファイルと、応用や補足に使うファイルを区別しています。

| 論文 | Lean ソースと検証記録 |
| --- | --- |
| [第8.4節](english/sec-tests.tex#L179) | [反標準代数](formalization/FRegularity/Anticanonical) |
| [第2〜3節](english/construction.tex) | [環の構成](formalization/FRegularity/Construction)、[F 正則性の判定](formalization/FRegularity/Foundations) |
| [第4〜5節](english/interpolation.tex) | [補間](formalization/FRegularity/Interpolation)、[Frobenius 写像](formalization/FRegularity/Frobenius) |
| [第6〜7節](english/generic.tex) | [一般ファイバー](formalization/FRegularity/GenericFiber)、[局所化](formalization/FRegularity/Localization)、[イデアル層](formalization/FRegularity/Sheaves) |
| [第8節](english/sec-tests.tex) | [テストイデアルとテスト指数](formalization/FRegularity/TestIdeals)、[F-signature と Hilbert–Kunz 重複度](formalization/FRegularity/HilbertKunz) |
| [第9節](english/sec-completion.tex) | [完備化と局所コホモロジー](formalization/FRegularity/Completion)、[Koszul コホモロジー](formalization/FRegularity/Koszul) |
| [第10節](english/sec-affine.tex) | [弱 F 正則な点の集合と plus closure](formalization/FRegularity/Affine) |
| [付録 A](english/appendices.tex) | [公理への依存の検査](formalization/FRegularity/FRegPaperAuditFull.lean)、[検証報告](verification/2026-12-14-f-regularity-fresh-replay.md)、[初回のカーネル検証記録](verification/2026-12-14-f-regularity-kernel-ledger.tsv) |

## 証明の再検証

elan が使える環境で、リポジトリのルートから実行します。Lean は 4.36.0 で、mathlib のリビジョンも固定しています。

```sh
cd formalization
lake exe cache get
lake build FRegularity
```

主定理とその依存先に絞る場合、最後の行は `lake build FRegularity.FRegPaperMain` です。各モジュールを個別にカーネルで再検証するには、[検証報告の手順](verification/2026-12-14-f-regularity-fresh-replay.md#rechecking-this-repository) を参照してください。

フォルダ整理後も、対象の251モジュールすべてでカーネルによる個別の再検証に成功しました。別に行った公理依存の検査では、246モジュールの5,783宣言と、個別に指定した4宣言が依存する公理は `propext`、`Classical.choice`、`Quot.sound` のみでした。[検証報告](verification/2026-12-14-f-regularity-fresh-replay.md) には、検査の範囲外で文献公理を使っている旧版の補助結果も記載しています。

## 原稿のビルド

各言語の原稿は、親ファイルが各節の TeX ファイルを順に読み込む構成です。[英語版](english/main.tex) には pdfLaTeX、[日本語第3版](japanese/v3/main.tex) には LuaLaTeX と `jlreq` を使います。それぞれリポジトリのルートから実行します。

```sh
(cd english && latexmk -pdf main.tex)
(cd japanese/v3 && latexmk -lualatex main.tex)
```

## 修正履歴

**2026年12月17日（版面）**　英語版と日本語版で、定理などの枠と証明の上下の間隔を amsthm の既定に合わせ、証明の上だけ少し狭くしました。本文と番号、英語版のページ数（48ページ）は変わりません。日本語版は54ページになりました。

**2026年12月17日**　第3版では旧定理 1.2 を定理 A・B に分け、応用を定理 C〜E にまとめました。旧第7・8節を第7節に統合し、旧第9〜11節を第8〜10節に繰り上げました。Claude Fable 5.2 を著者に加え、[第11節](english/ai-use.tex) で AI の利用を説明しました。命題 2.7、命題 8.5、命題 7.2 の前半は旧版の注意や本文から独立させました。命題 8.5 ではさらに、閉点を除く各点で反標準代数が Noether でなければ、その点の局所環が $\mathbb Q$-Gorenstein でないことを示しました。他の結果は変わりません。付録 A に結果ごとの Lean 宣言を載せました。これが Hexagon 第3版用の原稿です。

**2026年12月15日**　英語版の旧第1.4節（第3版の[第11節](english/ai-use.tex#L23-L25)）と日本語版に、どの結果についても優先権を主張しないと明記しました。これが Hexagon 第2版の原稿です。

**2026年12月14日**　英語版の旧第1.4節（第3版の[第1.1節](english/introduction.tex#L35)）で、4次元の局所環に関する [Bhatt らの系 M](https://arxiv.org/pdf/2012.15801v3#page=8) の仮定 $p>5$ を明記しました。本論文の反例はすべての素標数で成り立ちます。

## 利用条件

英語版の論文とその TeX ソースは [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) で利用できます。再利用の際は著者名とライセンスへのリンクを示し、変更した場合はその旨を明記してください。

[AdicNoetherian.lean](formalization/FRegularity/Upstream/AdicNoetherian.lean) には、[Apache License 2.0](formalization/FRegularity/Upstream/LICENSE-TauCeti) の下で Tau Ceti から取り入れて改変した証明が含まれます。
