# A common exponent for the abelianizations of open subgroups

Use the namespace `PatternCharacters.RegularTree`. A rooted tree automorphism is a permutation of all finite lists fixing the empty word and inducing a bijection of the children at every vertex. The sections are derived from its action. The alphabet is any finite type. Set D = m + 1, including m = 0.

* [RadRestriction.lean](RadRestriction.lean) takes any subgroup of permutations on the words of length at most D. The declaration `follows` identifies its group of finite type, `pattern_exponent` proves a single positive exponent for the topological abelianization of the depth-m stabilizer and `pattern_open` gives the assertion for every open subgroup. The exponent may depend on the subgroup.
* [RadMain.lean](RadMain.lean) also treats subgroups of the quotient of the full tree group by the depth-D stabilizer. In this formulation `radi` states the torsion conjecture. The bound `common_exponent` is uniform for all intermediate subgroups at the chosen depth. Each target is Mathlib's `TopologicalAbelianization`.
* [RadTopology.lean](RadTopology.lean) defines the level topology and proves the group laws are continuous, an open subgroup contains a level stabilizer, and approximation by commutators at all depths gives membership in the closed derived subgroup. [RadTree.lean](RadTree.lean), [RadSupport.lean](RadSupport.lean) and [RadPattern.lean](RadPattern.lean) build the tree action, the finite-index subgroups, and the independent copies. The equality of sections with the action on suffixes is `read_action`.
* [RadDefect.lean](RadDefect.lean) and [RadSubgroup.lean](RadSubgroup.lean) use the actual group of rationals modulo one. A correction by division produces a bounded torsion table on a finite group. Equal tables imply extension of the difference.
* [RadTower.lean](RadTower.lean), [RadArrows.lean](RadArrows.lean) and [RadOrbit.lean](RadOrbit.lean) work in the abstract recursion and prove the section action, orbit transfer identities and decomposition from copies. [RadStabilization.lean](RadStabilization.lean) proves stabilization and the uniform bound on characters. [RadPower.lean](RadPower.lean) uses character separation and yields approximation by the derived subgroup at every depth.

The effective stopping algorithm, elementary-divisor generating functions, and the application of Radi's earlier equivalence theorem are proved in the paper. The numerical example also has separate checks in the repository root.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 94 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

