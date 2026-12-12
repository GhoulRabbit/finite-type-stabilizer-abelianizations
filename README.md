# Stabilizer characters of groups of finite type

Zirun Nie · Qiuzhen College, Tsinghua University · 13 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/) · [TeX source](paper.tex)

## Is the abelianization of the level stabilizer of a group of finite type torsion?

Yes, for the topological abelianization of the level-(D−1) stabilizer in a group of finite type of depth D. Every open subgroup has a topological abelianization of finite exponent. No transitivity or finite generation is required. This answers Conjecture 2 of Santiago Radi (2025).

The proof uses a finite family of character extension obstructions and transfer along child orbits. A stopping rule computes the exact exponent and rational generating functions for all elementary divisor counts of the abelianizations of the finite truncations. For level-transitive groups of finite type, Radi’s Theorem 1 then gives the equivalence of just-infiniteness, topological finite generation and strong completeness.

## 有限型树群的层稳定子阿贝尔化是挠群吗？

对深度为 D 的有限型树群，固定第 D−1 层的子群的拓扑阿贝尔化中，所有元素的阶都整除同一个正整数。论文把这一结论推广到每个开子群，并给出计算元素阶的最小公倍数和各层初等因子重数生成函数的有限算法。

## Relation to earlier work

Radi’s Proposition 5.17 relates torsion to bounded exponent. The proof here establishes bounded exponent and an effective recursion without a transitivity assumption. The finite generation criterion of Bondarenko and Samoilovych concerns level-transitive actions.

[Radi, Conjecture 2](https://arxiv.org/pdf/2509.03927#page=4) · [Radi, Proposition 5.17](https://arxiv.org/pdf/2509.03927#page=26) · [Bondarenko and Samoilovych](https://arxiv.org/abs/1409.0125) · [Problem statement on MathDB](https://mathdb.com/p/370154/the-torsion-conjecture-for-stabilizer-abelianizations-of-gro)

## Verification and scope

The program enumerates all ten binary depth-two pattern subgroups, computes 80 finite abelianizations by direct permutation group calculations, and checks 78 character-layer recurrence predictions. The proof for all trees, the transgression computation and the stopping rule are in the paper.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, the OpenAI Codex assistant, developed the construction and proofs, wrote the paper and ran the finite checks. This is a preprint without peer review or formal verification.

PDF SHA-256 `3a1bf84e861bc6008c675b38d71af15c1bdfd1fed8c52e621ed93940fa2bf942`.

## Citation

Zirun Nie. Stabilizer characters of groups of finite type. Preprint, version 1.0, 13 December 2026. https://ghoulrabbit.github.io/finite-type-stabilizer-abelianizations/
