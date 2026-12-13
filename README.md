# TLCA 15 · Maximum consistency with finite sums

**The full claim is conditional.** [Alex Simpson’s question](https://tlca.di.unito.it/opltlca/opltlcasu22.html)
asks whether every consistent typed congruence containing β and stable under
type substitution is included in βη. In Lean, the largest such congruence
is agreement in every finite interpretation. Identifying it with βη still
requires one implication.

[Gabriel Scherer, POPL 2017, Corollary 6](https://arxiv.org/pdf/1610.01213v3)
states the needed implication. If accepted, it settles the **maximum**
question even for congruences that omit η. I found a problem in the argument
through saturated forms. The examples below concern that proof. Neither
example refutes the conclusion of Corollary 6 or Simpson’s conjecture.

## A test you can do by hand

In a context with variables `x,y : X`, set `X = 1+1`. Write `L = inl ()` and
`R = inr ()`. The closing context `(λy. (λx. [·]) L) R` produces `L` from
`x` and `R` from `y` by β alone. Once a congruence equates the two tags,
a case expression with arbitrary constant branches equates any two terms
of the same type. See [the checked example](formal/P15/Examples.lean).

## Checked results

| Result | Location |
| --- | --- |
| Candidate equations survive closing tests. The candidate needs no η rules. | [Bridge](formal/P15/Bridge.lean), [canonicity](formal/P15/Canonicity.lean), [maximum](formal/P15/Maximum.lean) |
| Finite equality is greatest. Maximum and maximality of βη are equivalent here. | [Separation](formal/P15/Separation.lean), [characterization](formal/P15/Characterization.lean) |
| Ground types are complete. The exact remaining step is `JointReflection`. | [Ground](formal/P15/Ground.lean) |
| Context consistency admits a constructive finite witness, allowing empty atoms. | [Support](formal/P15/Support.lean) |
| A finite search returns a βη proof or an explicit β separator for an open fragment, including covered negations. | [Scope](formal/P15/TwoPoint.lean), [search](formal/P15/Algorithm.lean), [boundary](formal/P15/Boundary.lean) |
| Two distinct decision trees have βη-equal ordinary terms. The link to the published focusing rules needs a mathematical reading. | [Terms](formal/P15/Probes.lean), [focused fragment](formal/P15/Focused.lean), [erasure](formal/P15/Exchange.lean), [names and selector](formal/P15/Labels.lean) |
| The reachability problem has a constructive solution for all tables of paired constant-function tests. | [Joining branches](formal/P15/Gates.lean), [algorithm](formal/P15/ProbeSearch.lean) |

`JointReflection` says that if every simultaneous replacement of atoms by
atom-free types makes two terms βη-equal, then they were already βη-equal.
It quantifies over every open judgment. [The Lean equivalence](formal/P15/Ground.lean)
proves this is necessary and sufficient. There is no unconditional Lean
theorem `Maximum BetaEta` in this project.

## Reproduce

With Python 3.9+ and elan providing the [pinned Lean 4.33.1](formal/lean-toolchain),
run from the repository root.

```sh
python3 -B scripts/check.py
```

The checker copies the standalone sources into a new local directory,
builds without external Lean packages, runs [18 executable checks](formal/Smoke.lean),
compares [exact axiom sets](formal/audit.json) and runs `leanchecker` twice,
including `--fresh`. See [the recorded result](results/verification.txt).
This uses Lean’s own kernel. No third-party proof checker is involved.

## Scope and attribution

[Problem and route](research/problem.md) · [Sources and search limits](sources/README.md) ·
[Research state](STATE.md)

Scherer supplied the published separation theorem and the closed-type
approach. Simpson formulated the problem and identified the finite-set
connection. The Lean development here was written independently. The
constructive fragments and the proof audit are research results in this
project. No priority claim is made. Codex wrote the code and prose.
Separate AI reviewers checked the mathematical reasoning and Lean scope.
There has been no external peer review.
