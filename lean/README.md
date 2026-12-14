# Free actions and measurable perfect matchings

The [paper](../paper.pdf) treats two questions of Riley Thornton. The formalization proves the full existence statement in [Question 5.1](https://arxiv.org/pdf/2512.17071#page=15) and parts of the argument for [Problem 42](https://arxiv.org/pdf/2507.03972#page=13).

## An action without a measurable perfect matching

[MatchMain.lean](MatchMain.lean) states `Matching.rigid_action`. The action is a homomorphism from the free group on an arbitrary countable index type to permutations of an explicit product space. [MatchThornton.lean](MatchThornton.lean) records its standard Borel, atomless and probability properties and the matching statement on its own.

Each group element preserves the given measure. Almost surely no nonidentity word fixes the point. Every generator is ergodic. For measurable sets of forward edges whose incoming and outgoing indicators sum to a constant finite degree, each set is null or conull, only finitely many labels occur, and the degree is twice their number. A matching may be merely a.e. measurable, involutive a.e. and adjacent a.e. It need not be assumed to preserve measure.

* [MatchSpace.lean](MatchSpace.lean) through [MatchLimit.lean](MatchLimit.lean) implement the digit space, the reflected bijections and their limit. Digit zero in the files is digit one of the paper.
* [MatchSchedule.lean](MatchSchedule.lean), [MatchIncidence.lean](MatchIncidence.lean) and [MatchSeparate.lean](MatchSeparate.lean) give the tests and the moment identities. [MatchFree.lean](MatchFree.lean) rules out fixed points of nonempty reduced walks up to null sets.
* [MatchInvolution.lean](MatchInvolution.lean) turns a matching into an incidence equation. [MatchRigid.lean](MatchRigid.lean) treats constant finite degree. [MatchGroup.lean](MatchGroup.lean) passes to the free group.

## Coding branches

In [MatchMain.lean](MatchMain.lean), `Matching.solution_space` gives the code and uniqueness modulo null sets for measurable solutions of the paired slot tests, together with the equivalence of convergence in the rows and convergence of the recovered branches. The tree may vary along a convergent sequence. A row is indexed by its completed digits and its number of trailing zeros.

[MatchReduction.lean](MatchReduction.lean) reduces each analytic subset of Baire space to rooted tree masks. [MatchSlots.lean](MatchSlots.lean) proves `Matching.complete_analytic_cover` for the slot predicates and the private-vertex calculation. [MatchCycle.lean](MatchCycle.lean) treats the odd cycle with arbitrarily many ports.

The proof over a general base, the realization of the slots by measure isomorphisms and their assembly into actions are in the paper. The uniform spectral gap and the classifications for paths and for compact homogeneous factors are also paper proofs. The [finite checks](../verify.py) can be run independently of Lean.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 282 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

