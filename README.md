# Measurable perfect matchings in Schreier graphs of free groups

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-13 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/matchings-rotation-factors/tree/ec91d3d5febd42ca633766d4c56e25c1dcaaba66)

[Paper page](https://ghoulrabbit.github.io/matchings-rotation-factors/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Measurable perfect matchings for free group actions

Can a free group act freely with no measurable perfect matching? How hard is it to tell?

Yes. For every rank from two to countable infinity we construct essentially free ergodic probability-measure-preserving actions whose spaces of measurable perfect matchings are homeomorphic to the branch spaces of prescribed trees. One generator varies continuously in the uniform metric. Even on a compact family of such actions the existence of a matching is complete analytic. A second construction gives rigidity of every measurable spanning subgraph of constant finite degree. With stabilizers allowed, degree three suffices even for a fixed orbit relation with a uniform spectral gap. In degree at most two the test is Borel. The last part classifies compact homogeneous factor tests for countably infinite amenable groups, with a Lie versus non-Lie dichotomy on ergodic actions.

[Thornton, Problem 42](https://arxiv.org/pdf/2507.03972#page=13) · [Thornton, Question 5.1 in Kun and Tóth](https://arxiv.org/pdf/2512.17071#page=15) · [Kun, treeings](https://arxiv.org/abs/2106.02013v3)

## 自由群作用的可测完美匹配

自由群的本质自由保测作用能没有可测完美匹配吗？如何判定存在性？

可以。对任意从二到可数无穷的秩，即便要求作用本质自由且遍历，匹配空间也能实现任意零维波兰空间。只连续改变一个生成元，就能让可测完美匹配与给定树的无穷分支逐一对应。因而存在性是完备解析的。这回答了 Riley Thornton 的两个问题。放宽自由性后，简单图的最大度从二升到三，存在性由 Borel 跃升到完备解析。在可数无限可和群的遍历作用上，固定非平凡紧齐性因子的判定复杂度由有效紧群是否为李群决定。Lean 完整验证了问题 5.1，并验证了问题 42 的树编码、分支对应和局部匹配条件。一般的提升构造及图上的完整归约见论文。

## Formal verification

The Lean theorem Matching.rigid_action proves the answer to Question 5.1, including essential freeness, ergodicity of each generator and the rigidity of constant finite degree. For Problem 42 Lean verifies the reduction to the two-slot conditions, the solution correspondence, its convergence criterion and the finite cycle and guard equations. The general relative lift, the realization by graph actions, the spectral estimates and the Borel classifications are proved in the paper.

Lean 4.19.0 rebuilt all 32 modules in an empty object directory. The verification record reports the axiom dependencies of 282 declarations. [Main file](lean/MatchMain.lean) · [Scope and reproduction](lean/README.md)

Run python verify.py with Python 3.10 or later to check the finite constructions and the priority calculation. [Finite checks](verify.py) · [Results](verification.txt).

Astra, an AI assistant from OpenAI, identified the questions, developed the proofs, wrote the manuscript, and implemented and checked the formalization and computations. This is a preprint.

PDF SHA-256 `aa029be1b884934af94b0d0cdc91bac454e0308213d311a5d768632d9258a8c0`.

## Citation

Zirun Nie. Measurable perfect matchings in Schreier graphs of free groups. Preprint, version 2, 2026-12-13. https://ghoulrabbit.github.io/matchings-rotation-factors/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/matchings-rotation-factors/tree/ec91d3d5febd42ca633766d4c56e25c1dcaaba66).
