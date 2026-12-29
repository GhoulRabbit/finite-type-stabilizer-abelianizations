# Formal results for groups of finite type

## Exponents of open-subgroup abelianizations

Use the namespace `PatternCharacters.RegularTree`. A rooted tree automorphism is a permutation of all finite lists fixing the empty word and inducing a bijection of the children at every vertex. The sections are derived from its action. The alphabet is any finite type. Set D = m + 1, including m = 0.

* [RadRestriction.lean](RadRestriction.lean) takes any subgroup of permutations on the words of length at most D. The declaration `follows` identifies its group of finite type, `pattern_exponent` proves a single positive exponent for the topological abelianization of the depth-m stabilizer and `pattern_open` gives the assertion for every open subgroup. The exponent may depend on the subgroup.
* [RadMain.lean](RadMain.lean) also treats subgroups of the quotient of the full tree group by the depth-D stabilizer. In this formulation `radi` states the torsion conjecture. The bound `common_exponent` is uniform for all intermediate subgroups at the chosen depth. Each target is Mathlib's `TopologicalAbelianization`.
* [RadTopology.lean](RadTopology.lean) defines the level topology and proves the group laws are continuous, an open subgroup contains a level stabilizer, and approximation by commutators at all depths gives membership in the closed derived subgroup. [RadTree.lean](RadTree.lean), [RadSupport.lean](RadSupport.lean) and [RadPattern.lean](RadPattern.lean) build the tree action, the finite-index subgroups, and the independent copies. The equality of sections with the action on suffixes is `read_action`.
* [RadDefect.lean](RadDefect.lean) and [RadSubgroup.lean](RadSubgroup.lean) use the actual group of rationals modulo one. A correction by division produces a bounded torsion table on a finite group. Equal tables imply extension of the difference.
* [RadTower.lean](RadTower.lean), [RadArrows.lean](RadArrows.lean) and [RadOrbit.lean](RadOrbit.lean) work in the abstract recursion and prove the section action, orbit transfer identities and decomposition from copies. [RadStabilization.lean](RadStabilization.lean) proves stabilization and the uniform bound on characters. [RadPower.lean](RadPower.lean) uses character separation and yields approximation by the derived subgroup at every depth.

The effective stopping algorithm, elementary-divisor generating functions, and the application of Radi's earlier equivalence theorem are proved in the paper. The numerical example also has separate checks in the repository root.

## Additional statements in version 3

The new files use the namespace `PatternLift`.

* [RadFixed.lean](RadFixed.lean) localizes an element in a subtree and constructs the kernels of the section maps at fixed vertices. [RadSmall.lean](RadSmall.lean) shows that smallness of an infinite pattern group forces a level at which its designated stabilizer moves each vertex by some element. [RadKernel.lean](RadKernel.lean) bounds depths of characters by bounding indices of open kernels. [RadNecessary.lean](RadNecessary.lean) uses character separation to prove `small_derived`, `small_finite_ab` and `pattern_necessary`. The last statement gives both necessary tests in the concrete word-tree model.
* [RadMarkers.lean](RadMarkers.lean) proves coverage under the local recoloring assumption and separation of the code sites. The proof in the paper supplies the group action realizing recoloring, the products on code sites, the localization of commutators and the density argument.
* [RadRecords.lean](RadRecords.lean) gives finite signatures including the joint images of pairs. [RadWords.lean](RadWords.lean) constructs the frame for a finite transversal. [RadSimultaneous.lean](RadSimultaneous.lean) transports a single bounded record per orbit, respecting all edge equations. [RadAssembly.lean](RadAssembly.lean), [RadCut.lean](RadCut.lean) and [RadConjugate.lean](RadConjugate.lean) give the product and extension homomorphisms and verify the ranges. [RadUniform.lean](RadUniform.lean) proves `uniform_cut` simultaneously for all cuts of a fixed frame and filtration and all targets containing the given kernel. The hypotheses supply the group decomposition, marked defects, conjugations and an existing solution killing some level in each branch. This argument gives existence of the bound. The tree realization and the explicit bound via positive records are in Section 8 of the paper.
* [RadPolynomials.lean](RadPolynomials.lean) treats arbitrary nondecreasing orbits of polynomials written as sums of monomials, with repetitions. The declaration `uniform_support` gives a common time bounded by the number of coordinates for any positive output. [RadGrowth.lean](RadGrowth.lean) bounds the time to repeat the pair of supports and strict-increase sets and proves that this pair evolves deterministically. [RadDecide.lean](RadDecide.lean) gives `count_test`. If two profiles at a and b coincide, a coordinate is bounded exactly when its values at a and b agree, in which case its final value has already been reached at a. The derivation of the particular polynomials, their application to embedding problems and the product and metric classification are in the paper.

## Lean 4.37.1

28 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 8 declarations now depend on `Classical.choice`.

* `PatternCharacters.RegularTree.act_inv`
* `PatternCharacters.RegularTree.act_mul`
* `PatternCharacters.RegularTree.act_nil`
* `PatternCharacters.RegularTree.act_one`
* `PatternCharacters.RegularTree.ker_restriction`
* `PatternCharacters.RegularTree.length_preserved`
* `PatternLift.profile_mem`
* `PatternLift.support_mem`

The following declaration no longer depends on `Classical.choice` and `Quot.sound`.

* `PatternLift.mon_grow`

142 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/finite-type-stabilizer-abelianizations/tree/0a04512e270cb09235c6ead92b0ca5f11a6b7c58).
