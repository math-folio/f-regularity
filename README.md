[English](README.md) · [日本語](README.ja.md)

# Weakly F-regular local domains that are not strongly F-regular

**Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra, and Tomoya Kobayashi** · December 14, 2026 · Revised December 17, 2026

[English PDF · v3](english/f-regularity-en.pdf) · [English TeX](english/main.tex) · [Japanese PDF · v3](japanese/v3/f-regularity-ja.pdf) · [Japanese TeX · v3](japanese/v3/main.tex) · [Main theorem in Lean](formalization/FRegularity/FRegPaperMain.lean#L235)

**Does weak F-regularity survive localization? Does it imply strong F-regularity?**

For every prime characteristic, we construct a ring that answers both of Hochster’s questions in the negative. Every ideal is tightly closed. Yet after we invert a single element $t$, one explicit ideal acquires a larger tight closure. The difference is exactly one dimension. In a quotient with basis $1,X,X^2$, passing to the quotient by the tight closure kills just the class of $X^2$.

By a theorem of Williams, [dimension four is the first possible case](english/introduction.tex#L32) for an F-finite counterexample. On December 9, 2026, Tomoya Kobayashi asked ChatGPT-6 Pro to settle whether weak and strong F-regularity are equivalent. It found a counterexample in that very dimension.

A single construction gives negative answers to [Hochster’s Questions 2–6](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18) in positive characteristic and [Brenner’s Problems 8.1–8.3](https://arxiv.org/pdf/0901.3051v1#page=19). Hochster’s Question 2 and Brenner’s Problem 8.1 ask the same question. The tables below group equivalent formulations and distinguish results about the local ring from those about its completion and its affine model.

**Use of AI.** ChatGPT-6 Pro found the counterexample in Theorem A during [this conversation](https://chatgpt.com/share/6b209aa3-e17c-83ec-9667-2e6fddfc0612). GPT-6.2 Astra and GPT-6.3 Astra formalized proofs in Lean 4 and wrote and revised the paper. Claude Fable 5.2 reorganized the exposition for version 3. [Section 11](english/ai-use.tex) describes each author’s role. [Appendix A](english/appendices.tex) explains what was checked in Lean. The manuscript has not undergone expert peer review. We do not claim priority for any result in it. If a result appears in earlier work, the credit belongs to that work.

> The Japanese version 3 translates the December 17 English revision and follows its section and theorem numbering. The December 15 Japanese edition is available as a [version 2 PDF](japanese/f-regularity.pdf) and [TeX source](japanese/f-regularity.tex).

## What changes when we invert one element?

Fix a prime $p$. [Theorem A](english/introduction.tex#L52) constructs a four-dimensional excellent, F-finite Cohen–Macaulay local domain $R$ of embedding dimension seven, essentially of finite type over $\mathbb F_p$. It is **weakly F-regular**, meaning $J^\ast=J$ for every ideal $J$, where $J^\ast$ denotes tight closure.

Put $R_t=R[1/t]$ and $K=\mathbb F_p(t)$. [Theorem B](english/introduction.tex#L88) compares the two orders of operations for the ideal $I=(a,b,c,X-Y,Y-Z)R$ from the [construction](english/introduction.tex#L65).

$$
I^\ast R_t=IR_t\ \subsetneq\ (IR_t)^\ast=IR_t+X^2R_t.
$$

The quotient $R_t/IR_t$ has basis $1,X,X^2$ over $K$. The kernel of the natural map to $R_t/(IR_t)^\ast$ is the one-dimensional $K$-subspace spanned by the class of $X^2$. The same calculation works at a height-three prime $\mathfrak p$ of $R$.

[Why does this happen?](english/introduction.tex#L103) Fix the nonzero element $\delta=abc$. For each Frobenius power $q=p^e$, let $s_q$ be the least nonnegative integer such that

$$
t^{s_q}\delta X^{2q}\in I^{[q]}.
$$

In $R_t$ we can cancel a different power of $t$ for each $q$. In $R$, using the same multiplier $\delta$ for a fixed $t^hX^2$ would require $s_q\le hq$ for all large $q$. [Proposition 7.2](english/generic.tex#L259) shows that $s_q$ grows at least as fast as a positive multiple of $q^{3/2}$.

[Why is every ideal of $R$ tightly closed?](english/introduction.tex#L267) The proof works modulo $t^M$ for each $M$. If $w\in J^\ast$, choosing a Frobenius power and a map separately for each $M$ gives $w\in J+t^MR$. Krull’s intersection theorem then gives $w\in J$.

## Which questions does this answer?

[Brenner and Monsky, p. 572](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n1-p15-p.pdf#page=4) gave a counterexample to localization in characteristic two. They asked about two restrictions separately. Our counterexample meets both restrictions at once. Every ideal is tightly closed to begin with, and only one element is inverted.

### The local ring and its localizations · [Theorem C](english/introduction.tex#L134)

| Question and source | What happens here |
| --- | --- |
| Does weak F-regularity survive localization? [Hochster Q2](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18), [Open Question 6.7](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/TightClosureStrongFeg.pdf#page=12), [Brenner 8.1](https://arxiv.org/pdf/0901.3051v1#page=19) | [Theorems A and B](english/introduction.tex#L52) give a weakly F-regular $R$ for which both $R_t$ and $R_{\mathfrak p}$ fail to be weakly F-regular. Thus $R$ fails to be F-regular. |
| Does tight closure commute with inverting one element? [Brenner 8.2](https://arxiv.org/pdf/0901.3051v1#page=20) | [Theorem 7.1](english/generic.tex#L207) computes the difference exactly. The class of $X^2$ spans a one-dimensional space over $K$. |
| Does weak F-regularity imply strong F-regularity? [Hochster Q4](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18), [Aberbach–Huneke–Polstra, Conj. 1.1](https://arxiv.org/pdf/2301.02202v2#page=1), [Schwede–Tucker, Conj. 5.10](https://arxiv.org/pdf/1104.2000v2#page=17) | Ordinary Frobenius splits, yet the same nonzero $\delta$ [obstructs splitting](english/introduction.tex#L113) for every $e\ge 1$. No $R$-linear map $F_{\ast}^e R\to R$ sends $F_{\ast}^e\delta$ to $1$. |
| Does weak F-regularity imply semi F-regularity? [Epstein, before Prop. 4.20](https://arxiv.org/pdf/2206.11949v5#page=16) | Failure on the principal open set $D(t)$ rules this out. [Corollary 7.4](english/generic.tex#L322) also gives a coherent ideal sheaf whose tight closure fails to be quasi-coherent. |
| Do the finitistic and big test ideals agree? [Schwede–Tucker, Conj. 5.14](https://arxiv.org/pdf/1104.2000v2#page=17) | [Theorem 8.1](english/sec-tests.tex#L43) gives $\tau_{\mathrm{fg}}(R)=R$ and $\tau_b(R)=\mathfrak p$. After inverting $t$, both test ideals equal $\mathfrak p R_t$. |
| Must a pair of ideals attain the F-signature? [Schwede–Tucker, Q8.37](https://arxiv.org/pdf/1104.2000v2#page=30) | For every strict inclusion of ideals primary to the maximal ideal, the normalized Hilbert–Kunz multiplicity difference is positive. [Their infimum](english/sec-tests.tex#L226) is $s(R)=0$. |
| Does a local splinter have to be strongly F-regular? [Bhatt et al., expectation in Remark 6.16](https://arxiv.org/pdf/2012.15801v3#page=67) | Every module-finite domain extension of $R$ splits as an $R$-module. Yet strong F-regularity fails. [Corollary 8.8](english/sec-tests.tex#L316) also gives a three-dimensional splinter $R_{\mathfrak p}$ where even weak F-regularity fails. |

The question whether **F-regularity** implies **strong F-regularity** remains outside the scope of this example. F-regularity requires weak F-regularity at every localization. See [§1.4](english/introduction.tex#L243).

### The completion · [Theorem D](english/introduction.tex#L163)

Let $T=\widehat R$ with maximal ideal $\mathfrak n$. It is still weakly F-regular. The ideal $L=IT$ is primary and $\dim T/L=1$.

| Question and source | What happens here |
| --- | --- |
| Can a single constant $b$ make $\mathfrak n^{bq}$ annihilate $H^0_{\mathfrak n}(T/L^{[q]})$ for every $q$? [Hochster Q3](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18) | The [least annihilating exponent](english/sec-completion.tex#L77) is at least a positive multiple of $q^{3/2}$ for all sufficiently large $q$. |
| Can one choose parameters so the Koszul cohomology kernels stabilize at a common stage? [Hochster Q5](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18) | [For every canonical ideal and system of parameters](english/sec-completion.tex#L174), the [stabilization stage](english/sec-completion.tex#L233) grows at least as fast as a positive multiple of $\sqrt q$. |
| Can finitely generated submodules detect tight closure in an Artinian module? [Lyubeznik–Smith, Conj. 8.1](https://sites.lsa.umich.edu/kesmith/wp-content/uploads/sites/1309/2024/07/finaltest.pdf#page=28) | Set $D=T/L$. [Proposition 9.4](english/sec-completion.tex#L113) puts the nonzero class of $X^2/t$ in the tight closure of zero in $D[1/t]/D$. In each finitely generated submodule, the tight closure of zero is zero. |
| Can a fixed pair of $\mathfrak n$-primary ideals recover the F-signature or all splitting numbers? [Polstra–Tucker, Q7.2 and Q7.3](https://arxiv.org/pdf/1608.02678v2#page=30) | [Corollary 9.2](english/sec-completion.tex#L53) rules out both proposed formulas. Every strict pair has positive Hilbert–Kunz difference, whereas $s(T)=0$. |

### The affine model · [Theorem E](english/introduction.tex#L195)

Use $k[t]$ as the coefficient ring in the same construction, with $k$ a perfect field of characteristic $p$. Write $C$ for the resulting algebra.

| Question and source | What happens here |
| --- | --- |
| Is the weakly F-regular locus open? [Hochster Q6](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2024/10/tcms.pdf#page=18) | Along a line, [only the origin](english/sec-affine.tex#L95) is weakly F-regular. Openness fails even on closed points over an algebraically closed field. |
| Do tight closure and plus closure agree in a domain of finite type over a finite field? [Brenner 8.3](https://arxiv.org/pdf/0901.3051v1#page=20) | Take $k=\mathbb F_p$ and put $J=(a,b,c,X-Y,Y-Z)C[1/t]$. [Theorem 10.3](english/sec-affine.tex#L139) gives $X^2\in J^\ast\setminus J^+$. No module-finite domain extension puts $X^2$ in the extended ideal. |

**Related examples.** [Hexagon 2611.00204v1, Theorems B and C](https://hexagonmath.org/pdf/2611.00204v1#page=2) also reports a three-dimensional splinter and a ring with unequal test ideals. Here the test ideals differ in a Cohen–Macaulay ring with residue field $\mathbb F_p$ and $\tau_{\mathrm{fg}}(R)=R$. [Trung–Truong, Theorem A(1)](https://arxiv.org/pdf/2611.12008v1#page=2) report superlinear annihilation in characteristic two with a two-dimensional quotient. Here the quotient has dimension one in every prime characteristic.

## From the paper to Lean

[Theorem A](english/introduction.tex#L52) is formalized as [`FRegularity.PaperMain.closed_vertex_main`](formalization/FRegularity/FRegPaperMain.lean#L235). The statement uses the same ring, prime, ideal and elements throughout.

The repository contains 249 Lean files for mathematical results and supporting lemmas, two audit files and one [library entry point](formalization/FRegularity.lean). The [dependency report](verification/2026-12-14-f-regularity-fresh-replay.md) distinguishes the modules used by the main proof from those for its applications.

| Paper | Lean sources |
| --- | --- |
| [§8.4](english/sec-tests.tex#L179) | [Anticanonical algebra](formalization/FRegularity/Anticanonical) |
| [§§2–3](english/construction.tex) | [Construction of the ring](formalization/FRegularity/Construction) and [criteria for F-regularity](formalization/FRegularity/Foundations) |
| [§§4–5](english/interpolation.tex) | [Interpolation](formalization/FRegularity/Interpolation) and [Frobenius maps](formalization/FRegularity/Frobenius) |
| [§§6–7](english/generic.tex) | [Generic fiber](formalization/FRegularity/GenericFiber), [localization](formalization/FRegularity/Localization) and [the ideal subsheaf](formalization/FRegularity/Sheaves) |
| [§8](english/sec-tests.tex) | [Test ideals and test exponents](formalization/FRegularity/TestIdeals), [F-signature and Hilbert–Kunz multiplicity](formalization/FRegularity/HilbertKunz) |
| [§9](english/sec-completion.tex) | [Completion and local cohomology](formalization/FRegularity/Completion) and [Koszul cohomology](formalization/FRegularity/Koszul) |
| [§10](english/sec-affine.tex) | [Weakly F-regular locus and plus closure](formalization/FRegularity/Affine) |
| [Appendix A](english/appendices.tex) | [Full audit](formalization/FRegularity/FRegPaperAuditFull.lean), [verification report](verification/2026-12-14-f-regularity-fresh-replay.md) and [original kernel replay ledger](verification/2026-12-14-f-regularity-kernel-ledger.tsv) |

## Checking the proofs

With elan installed, run the following commands from the repository root. The project pins Lean 4.36.0 and the mathlib revision.

```sh
cd formalization
lake exe cache get
lake build FRegularity
```

To build just the main theorem and its imports, use `lake build FRegularity.FRegPaperMain` for the last step. For the separate kernel checks, see the [replay instructions](verification/2026-12-14-f-regularity-fresh-replay.md#rechecking-this-repository).

The kernel replay succeeded for all 251 targets after the files were grouped by topic. The separate axiom audit covered 5,783 declarations in 246 modules and four additional named declarations. Their dependencies used only `propext`, `Classical.choice` and `Quot.sound`. The [report](verification/2026-12-14-f-regularity-fresh-replay.md) identifies the earlier auxiliary results that use literature assumptions outside this scope.

## Building the manuscripts

Each edition has one root file that loads the sections in order. The [English root](english/main.tex) uses pdfLaTeX. The [Japanese version 3 root](japanese/v3/main.tex) uses LuaLaTeX and `jlreq`. Run each command from the repository root.

```sh
(cd english && latexmk -pdf main.tex)
(cd japanese/v3 && latexmk -lualatex main.tex)
```

## Revision history

**December 17, 2026 (layout).** In both editions the vertical spacing around boxed statements and proofs now follows the amsthm defaults, with slightly less space above a proof. The text, the numbering and the length of the English paper (48 pages) are unchanged. The Japanese edition now has 54 pages.

**December 17, 2026.** Version 3 splits the former Theorem 1.2 into Theorems A and B and presents the applications as Theorems C–E. Former Sections 7 and 8 now form Section 7, and Sections 9–11 become Sections 8–10. Claude Fable 5.2 joins the author list. [Section 11](english/ai-use.tex) describes the use of AI. Propositions 2.7 and 8.5 and the first assertion of Proposition 7.2 were previously unnumbered. Proposition 8.5 now also shows that at every point of the punctured spectrum where the anticanonical algebra is non-Noetherian, the local ring is not $\mathbb Q$-Gorenstein. The other results are unchanged. Appendix A now matches results with Lean declarations. This is the source prepared for Hexagon version 3.

**December 15, 2026.** §1.4 (in version 3, [§11](english/ai-use.tex#L23-L25)) and the Japanese edition now state that we do not claim priority for any result in the paper. This is the source of Hexagon version 2.

**December 14, 2026.** §1.4 (in version 3, [§1.1](english/introduction.tex#L35)) now states the hypothesis $p>5$ in the four-dimensional result of [Bhatt et al., Corollary M](https://arxiv.org/pdf/2012.15801v3#page=8). Our counterexample holds in every prime characteristic.

## Reuse

The English paper and its TeX sources are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Give credit to the authors, link to the license and indicate any changes.

[AdicNoetherian.lean](formalization/FRegularity/Upstream/AdicNoetherian.lean) includes proofs adapted from Tau Ceti under the [Apache License 2.0](formalization/FRegularity/Upstream/LICENSE-TauCeti).
