# Stabilizer characters of groups of finite type

Zirun Nie · Qiuzhen College, Tsinghua University · Version 3.0 · 20 December 2026

[Paper page](https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/) · [Full PDF](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/0a04512e270cb09235c6ead92b0ca5f11a6b7c58). The manuscript remains at version 3.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Topological finite generation of finitely constrained tree groups

When is a finitely constrained tree group topologically finitely generated?

Let G be an infinite group of finite type on a rooted tree, specified by patterns of depth D. Let K be the pointwise stabilizer of level D−1. Then G is topologically finitely generated exactly when the topological abelianization of K is finite and G has no finite orbit on the boundary. The test is effective without level transitivity. When it succeeds, a prefix code gives finite-state generators of a dense self-similar subgroup. Smallness and strong completeness are equivalent to finite generation in this class.

## Torsion in the abelianization of level stabilizers

Is the abelianization of the level stabilizer of a group of finite type torsion?

Yes. The topological abelianization of every open subgroup has finite exponent. This answers Santiago Radi’s Conjecture 2. We compute the cyclic factors of the full profinite abelianization and decide bi-Lipschitz group isomorphism for the level metrics. The finite quotients alone can be misleading. In one family, exponentially many factors of order p are visible in every sufficiently deep truncation, yet no such direct factor survives in the limit.

[Radi, Conjecture 2](https://arxiv.org/pdf/2509.03927#page=4) · [Radi, Proposition 5.17](https://arxiv.org/pdf/2509.03927#page=26) · [Bondarenko and Samoilovych](https://arxiv.org/abs/1409.0125) · [Problem statement on MathDB](https://mathdb.com/p/370154/the-torsion-conjecture-for-stabilizer-abelianizations-of-gro)

## Bounds on lifting depth for finite quotients

How many more levels suffice to lift a finite quotient?

For finite embedding problems with an arbitrary finite kernel H, the defining pattern and the order of H bound the extra depth needed to preserve the image of a solution. A polynomial recursion counts homomorphisms of prescribed image and decides whether the number of continuous solutions is finite. The method includes nonabelian kernels.

## 有限型树群的拓扑有限生成性与层稳定子

有限型树群何时拓扑有限生成？层稳定子的阿贝尔化是挠群吗？

对由深度 D 的模式定义的无限树群 G，令 K 为第 D−1 层的逐点稳定子。G 拓扑有限生成的充要条件是 K 的拓扑阿贝尔化有限，且 G 在边界上没有有限轨道。该判据适用于非层传递作用，并给出有限状态生成元。论文证明了 Radi 猜想 2，计算每个开子群的拓扑阿贝尔化，包括无限乘积的循环因子重数。对非阿贝尔核的有限嵌入问题也能给出统一的提升深度界。

## Main results

- [Page 2 — The finite generation criterion and Radi’s conjecture](paper.pdf#page=2)
- [Page 4 — Orbit transfer and extension obstructions](paper.pdf#page=4)
- [Page 7 — The effective recursion for character layers](paper.pdf#page=7)
- [Page 10 — The fixed-ray test and the prefix code](paper.pdf#page=10)
- [Page 13 — Finite embedding problems with nonabelian kernels](paper.pdf#page=13)
- [Page 16 — Counting solutions and deciding finiteness](paper.pdf#page=16)
- [Page 17 — Cyclic factors of the profinite abelianization](paper.pdf#page=17)
- [Page 19 — Bi-Lipschitz group isomorphism](paper.pdf#page=19)
- [Page 20 — Factors that disappear after a prescribed delay](paper.pdf#page=20)
- [Page 22 — Binary examples and the dihedral threshold](paper.pdf#page=22)
- [Page 24 — Scope of verification](paper.pdf#page=24)

## Proofs and reproduction

Lean 4.37.1 checks the finite-exponent result for all open subgroups directly on the word tree. Under smallness it proves finiteness of the stabilizer abelianization and existence of a depth with no fixed vertex for an infinite pattern group. It also verifies the uniform replacement argument for abstract cuts, the support and counting tests for nonnegative polynomial recursions, and the combinatorics of the prefix code. The construction of the generators and of the polynomial system, the effective exponent algorithm and the classification of the profinite product are proved in the text. The audit lists 151 statements in 28 modules.

[Lean guide](lean/README.md) · [Word-tree exponent theorem](lean/RadRestriction.lean) · [Necessary conditions](lean/RadNecessary.lean) · [Uniform cut](lean/RadUniform.lean) · [Counting test](lean/RadDecide.lean) · [Rebuild record](lean/verification-4.37.1.json)

Independent permutation computations cover the ten binary depth-two pattern subgroups, 80 finite abelianizations and 78 character-layer predictions. For the binary parity group the image counts for lifts to the dihedral and quaternion groups of order sixteen agree with exhaustive enumeration through depth four. The recursion gives 4,096 lifts to each at depth twelve. The dihedral group of order eight admits sixteen surjective lifts already at depth four.

Run both scripts in the repository root with the Python 3.10 or later standard library.

```sh
python verify.py
python kernel_counts.py
```

[Character checks](verify.py) · [Output](verification.txt) · [Lift counts](kernel_counts.py) · [Output](kernel_counts.txt)

Astra, an AI assistant from OpenAI, identified the problem, developed the proofs, wrote the manuscript and implemented the formal and finite checks. This is a preprint.

PDF SHA-256 `750f5ed2fc669772a8f6e5878524e6d3d737fc9c036f78de9020bf8ecb8d6fed`

## Citation and versions

Zirun Nie. Stabilizer characters of groups of finite type. Preprint, version 3.0, 20 December 2026. https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/v3.0

- [v3.0](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/v3.0) adds the generation criterion, uniform lifting and counting, profinite product and metric classification, delayed factors and 57 new formal checks.
- [v2.0](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/v2.0) added the formal proof of Radi’s conjecture and the open-subgroup exponent bound. [Typeset v2](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/298de8993647e1ca69524c0153b2290da1d59edb)
- [v1.0](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/v1.0) gives the character transfer, transgression recursion, finite-exponent argument and rational series. [First commit](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/79008cabd411d0cd87a2974ad34aaf6353d4a688)
