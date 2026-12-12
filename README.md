# Stabilizer characters of groups of finite type

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-13 · [Version 1, 2026-12-13](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/79008cabd411d0cd87a2974ad34aaf6353d4a688)

[Paper page](https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Is the abelianization of the level stabilizer of a group of finite type torsion?

Yes, for the topological abelianization of the level-(D−1) stabilizer in a group of finite type of depth D. Every open subgroup has a topological abelianization of finite exponent. No transitivity or finite generation is required. This answers Conjecture 2 of Santiago Radi (2025). The proof uses a finite family of character extension obstructions and transfer along child orbits. A stopping rule computes the exact exponent and rational generating functions for all elementary divisor counts of the abelianizations of the finite truncations. For level-transitive groups of finite type, Radi’s Theorem 1 then gives the equivalence of just-infiniteness, topological finite generation and strong completeness.

[Radi, Conjecture 2](https://arxiv.org/pdf/2509.03927#page=4) · [Radi, Proposition 5.17](https://arxiv.org/pdf/2509.03927#page=26) · [Bondarenko and Samoilovych](https://arxiv.org/abs/1409.0125) · [Problem statement on MathDB](https://mathdb.com/p/370154/the-torsion-conjecture-for-stabilizer-abelianizations-of-gro)

## 有限型树群的层稳定子阿贝尔化是挠群吗？

对深度为 D 的有限型树群，固定第 D−1 层的子群的拓扑阿贝尔化中，所有元素的阶都整除同一个正整数。论文把这一结论推广到每个开子群，并给出计算元素阶的最小公倍数和各层初等因子重数生成函数的有限算法。 Lean 从有限词树上的自同构、允许的局部置换群和层拓扑出发，核验了原猜想及其对开子群的推广。精确指数算法与有理生成函数由正文证明。

## Formal verification

Lean proves Radi's Conjecture 2 directly on finite-word tree automorphisms. It also proves the finite-exponent conclusion for all open subgroups, with a single bound at a fixed depth. The effective algorithms, generating functions and application of Radi's earlier equivalence theorem are established in the paper.

Lean 4.19.0 rebuilt all 13 modules in an empty object directory. The verification record reports the axiom dependencies of 94 declarations. [Main file](lean/RadRestriction.lean) · [Scope and reproduction](lean/README.md)

The independent Python check enumerates all ten binary depth-two pattern subgroups, computes 80 finite abelianizations and tests 78 recurrence predictions. Run `python verify.py` with Python 3.10 or later and its standard library. [Finite checks](verify.py) · [Results](verification.txt).

Astra, the OpenAI Codex assistant, developed the proofs, wrote the manuscript, and implemented and checked the formalization. This is a preprint.

PDF SHA-256 `01d824b174b483af958f61204431f61f93d22d426bfb502aae496357e2d034ac`.

## Citation

Zirun Nie. Stabilizer characters of groups of finite type. Preprint, version 2, 2026-12-13. https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/79008cabd411d0cd87a2974ad34aaf6353d4a688).
