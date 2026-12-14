# Weakly F-regular local domains that are not strongly F-regular

**ChatGPT-6 Pro, GPT-6.2, GPT-6.3, and Tomoya Kobayashi** · December 14, 2026

[English paper (PDF)](english/f-regularity-en.pdf) · [TeX source](english/main.tex) · [日本語版 PDF](papers/f-regularity/f-regularity.pdf) · [日本語版 TeX](papers/f-regularity/f-regularity.tex)

The paper constructs a four-dimensional local domain in each prime characteristic in which every ideal is tightly closed. After one element is inverted, the tight closure of a particular ideal grows by exactly one dimension over the fraction field of the coefficient ring.

## Use of AI

ChatGPT-6 Pro discovered the counterexample in Theorem 1.2. GPT-6.2 and GPT-6.3 formalized the proofs in Lean 4 and wrote and revised the manuscript. The paper has not undergone expert peer review, and priority has not been established.

## Lean verification

[Main theorem](formalization/LiftingProblem/FRegPaperMain.lean) · [Audit module](formalization/LiftingProblem/FRegPaperAuditFull.lean) · [Verification report](research/runs/2026-12-14-f-regularity-fresh-replay.md) · [Kernel replay ledger](research/runs/2026-12-14-f-regularity-kernel-ledger.tsv)

With elan installed, run these commands from the repository root to build the audit module and its dependencies.

```sh
cd formalization
lake exe cache get
lake build LiftingProblem.FRegPaperAuditFull
```

Appendix A describes the correspondence between the paper and the formal statements. The recorded run used Lean 4.36.0 and checked 251 modules individually with `leanchecker`. The separate axiom audit covered all declarations in 246 modules and four selected earlier declarations. Some historical auxiliary declarations outside that scope use literature axioms.

[AdicNoetherian.lean](formalization/LiftingProblem/Upstream/AdicNoetherian.lean) contains proofs adapted from Tau Ceti under the [Apache License 2.0](formalization/LiftingProblem/Upstream/LICENSE-TauCeti).

## Building the manuscripts

The English edition uses pdfLaTeX. The Japanese edition uses LuaLaTeX and `jlreq`. Run each command from the repository root.

```sh
(cd english && latexmk -pdf main.tex)
(cd papers/f-regularity && latexmk -lualatex f-regularity.tex)
```

## 日本語版

[弱 F 正則だが強 F 正則でない局所整域とその応用](papers/f-regularity/f-regularity.pdf)

任意の素標数で、すべてのイデアルが自身の tight closure に等しい4次元局所整域を構成します。一つの元を逆にすると、あるイデアルの tight closure が係数体上でちょうど1次元分だけ大きくなります。主定理は第1.2節、AIの使用については第1.8節、Leanの検証範囲は付録Aに記載しています。
