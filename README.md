# TLCA 15 · Maximum consistency with finite sums

**The full claim is conditional.** [Alex Simpson’s question](https://tlca.di.unito.it/opltlca/opltlcasu22.html)
asks whether every consistent typed congruence containing β and stable under
type substitution is included in βη. In Lean, the largest such congruence
is agreement in every finite interpretation. Identifying it with βη still
requires one implication.

[Gabriel Scherer, POPL 2017, Corollary 6](https://arxiv.org/pdf/1610.01213v3)
states the needed implication. If accepted, it settles the **maximum**
question even for congruences that omit η. I found a problem in the argument
through saturated forms. The [audit](paper/separation-audit.md) gives two examples. Neither
example refutes the conclusion of Corollary 6 or Simpson’s conjecture.

## Working papers

| Paper | LaTeX source | Compiled paper | Reading notes |
| --- | --- | --- | --- |
| 1. Which maximum follows from separation? | [LaTeX](paper/maximum.tex) | [PDF](paper/maximum.pdf) | [Text](paper/maximum.md) |
| 2. Two tests of the proposed separation proof | [LaTeX](paper/separation-audit.tex) | [PDF](paper/separation-audit.pdf) | [Text](paper/separation-audit.md) |
| 3. Constructive separation with empty types | [LaTeX](paper/constructive.tex) | [PDF](paper/constructive.pdf) | [Text](paper/constructive.md) |
| 4. Separating the two remaining questions | [LaTeX](paper/support-reduction.tex) | [PDF](paper/support-reduction.pdf) | [Text](paper/support-reduction.md) |

All four papers use [the same local style](paper/tlca15.sty). References
and tables are in the LaTeX sources. See the [review record](reviews/2026-12-13.md)
for what was checked independently.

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
| One common nonempty size per model suffices. The remaining implication splits into two statements. | [Splitting](formal/P15/Split.lean), [transfer](formal/P15/Transfer.lean), [common size](formal/P15/Uniform.lean), [fixed signs](formal/P15/Fixed.lean) |
| Context consistency admits a constructive finite witness, allowing empty atoms. | [Support](formal/P15/Support.lean) |
| A finite search returns a βη proof or an explicit β separator for an open fragment, including covered negations. | [Scope](formal/P15/TwoPoint.lean), [search](formal/P15/Algorithm.lean), [boundary](formal/P15/Boundary.lean) |
| Two distinct decision trees have βη-equal ordinary terms. The link to the published focusing rules needs a mathematical reading. | [Terms](formal/P15/Probes.lean), [focused fragment](formal/P15/Focused.lean), [erasure](formal/P15/Exchange.lean), [names and selector](formal/P15/Labels.lean) |
| Tables of paired constant tests are βη-equal exactly when they agree on every reachable row. | [Joining branches](formal/P15/Gates.lean), [algorithm](formal/P15/ProbeSearch.lean), [row criterion](formal/P15/Rows.lean) |
| Two arbitrary arguments to one fresh observer reduce to three equations. A finite search works for the background and argument types of paper 3, section 4. | [Reduction and search](formal/P15/Pair.lean) |
| With more queries, the smallest model separating a tuple test from constant right has exactly n points at its atom, for every n. | [Size bound and separator](formal/P15/Many.lean) |

`JointReflection` says that if every simultaneous replacement of atoms by
atom-free types makes two terms βη-equal, then they were already βη-equal.
It quantifies over every open judgment. [The Lean equivalence](formal/P15/Ground.lean)
proves this is necessary and sufficient. There is no unconditional Lean
theorem `Maximum BetaEta` in this project.

[The final reduction](formal/P15/Fixed.lean) separates two issues. Can
one discharge the two assumptions X and X → 0 when both separately give
the same equation? When all relevant atoms already have one of those
witnesses, does agreement for one varying common size of the inhabited
atoms suffice for βη? The reduction proves both are necessary and
together sufficient.

## Reproduce

### Papers

From the repository root, use Python 3.9+ and Tectonic 0.17.0 with its default
TeX bundle v33. The first build can download missing TeX resources.

```sh
python3 -B scripts/build-paper.py
```

To verify the committed PDFs, run `python3 -B scripts/build-paper.py --check`
on a fresh checkout. Append `--cached` for offline use with a populated cache.
The [build script](scripts/build-paper.py) copies just the four sources and
the style into a clean directory, fixes the build date and compiles one paper
at a time. It limits each run to 90 seconds and the four runs to three minutes.
The check compares each PDF byte for byte and leaves the originals untouched.

### Lean proofs

With Python 3.9+ and elan providing the [pinned Lean 4.33.1](formal/lean-toolchain),
run from the repository root.

```sh
python3 -B scripts/check.py
```

The checker copies the standalone sources into a new local directory,
builds without external Lean packages, runs [39 executable checks](formal/Smoke.lean),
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
