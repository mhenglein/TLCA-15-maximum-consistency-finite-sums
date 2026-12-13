# TLCA 15 · Maximum consistency with finite sums

[Read the main paper](paper/maximum.pdf) · [LaTeX](paper/maximum.tex) ·
[Lean proof](formal/P15/Simpson.lean) · [Reproduce](#reproduce)

**Yes.** [Alex Simpson’s Problem 15](https://tlca.di.unito.it/opltlca/opltlcasu22.html)
asks whether equality in all bicartesian closed categories is the greatest
consistent typed congruence containing β and closed under type substitution.
Lean proves this end to end for [open terms with weakening](formal/P15/Simpson.lean)
and [closed terms alone](formal/P15/ClosedMaximum.lean). Both results
cover arbitrary type order, products, sums, 0 and 1. The competing
congruence need not contain η. Maximality among extensions follows.

**What Scherer already stated.** [Gabriel Scherer’s Corollary 6](https://arxiv.org/pdf/1610.01213v3#page=12)
identifies contextual equivalence with strong βη, including the empty
type. It suffices for the full maximum. A competing congruence must
give the same answer to every closed Boolean test. Equating opposite
answers would equate every pair of terms by β alone.

**What this paper adds.** The [self-contained proof](paper/maximum.pdf)
gives that short deduction in Sections 1–3. Sections 4–6 and the
appendices prove the required separation result independently, using
an atom case rule and one finite interpretation of all the calls on a
path. Lean checks the proof through to categorical equality. Sections
7–8 give the constructive separator, single-atom tests and closed proof.
The companion papers are optional.

**Which terms?** Simpson omits contexts in the question. His
[earlier paper, Section 5](https://www.pure.ed.ac.uk/ws/portalfiles/portal/12417852/download.pdf#page=10)
uses closed terms. The new proof covers this convention with finite sums
and β alone. The [review](reviews/2026-12-13.md#fresh-review-of-the-statement)
found no gap in the structural proof. There is a
[counterexample](formal/P15/LocalRules.lean) if equations need not
survive adding a variable *and* a distinction in an open context
counts as consistency even when all closed pairs agree.
Section 8 of the main paper explains the distinction.

**Result.** `P15.identification` proves that Simpson’s categorical
equality is exactly strong βη. Each category that is not a preorder
already gives the same equations. This includes
[all finite sets and functions](formal/P15/FiniteSets.lean).
For each unequal pair, one ground type substitution separates it in
every such category.

**Prior work.** Simpson proposed the single-category formulation.
[Tabatabai’s Corollary 7.2.14](https://arxiv.org/pdf/2408.09488v2#page=97)
derives it from finite completeness.
Our [audit](paper/separation-audit.pdf) questions two steps in Scherer’s
argument. Neither example refutes the conclusion. Our proof uses
neither corollary. We make no claim of priority.

## How the proof works

For example, take two variables `y, x : X`. Replace `X` by `1 + 1`.
Close the term by binding `x` to the left tag and `y` to the right tag.
The same test gives opposite answers by β. Thus no candidate can equate
the variables. The general proof constructs such a test for any unequal
pair, even at higher types.

- [`Tracking.atomCase`](formal/P15/Discharge.lean) removes the two
  extra assumptions X and X → 0 from proofs of the same equation.
- [`Diagrams.fixedReflection` and `fullMaximum`](formal/P15/Solution.lean)
  close the remaining implication. A diagram records the Boolean replies
  to calls. Testing arguments on fresh names lets us [build one finite
  model](formal/P15/SemanticModel.lean) and [prove that the term has
  the requested result](formal/P15/Simulation.lean).
- [`Witness.alternative`](formal/P15/Witness.lean) proves either βη
  equality or the existence of one ground type substitution and one
  closing context producing opposite Boolean tags by β alone.
- [`Searching.separator`](formal/P15/Searching.lean) takes a proof of
  inequivalence and computes the substitution and closing context.
  The tests find separating examples at sizes 0, 1, 2 and 3.
- [Categorical soundness](formal/P15/CatSound.lean) and
  [type substitution](formal/P15/Reindex.lean) make the equations of each
  category a candidate whenever some parallel arrows differ. The
  syntactic maximum then gives the reverse inclusion.
- On closed terms, [application of fixed closed functions](formal/P15/ClosedTerms.lean)
  suffices. The upper bound needs only one atom replaced at a time by a
  ground type. [Ordinary β](formal/P15/Reduction.lean) consists exactly
  of the five contraction rules closed under constructors and equivalence.

**Scope.** The main theorem has no open Lean premise. The categorical
proof uses natural numbers as atom names, [chosen universal properties](formal/P15/Bicartesian.lean)
and allows separate universe levels for objects and arrows.
The general disjunction lives in `Prop`. The executable separator
requires evidence of inequivalence. Paper 3 gives decision procedures
for restricted inputs. The [proof guide](STATE.md)
records the limits, prior work and checks. Two AI reviewers examined
the mathematics and Lean. There has been no external peer review.

## Working papers

| Read the PDF | Editable source |
| --- | --- |
| [1. Maximum consistency with finite sums](paper/maximum.pdf) | [LaTeX](paper/maximum.tex) |
| [2. Two tests of the proposed separation proof](paper/separation-audit.pdf) | [LaTeX](paper/separation-audit.tex) |
| [3. Constructive separation with empty types](paper/constructive.pdf) | [LaTeX](paper/constructive.tex) |
| [4. Proving the atom case rule](paper/support-reduction.pdf) | [LaTeX](paper/support-reduction.tex) |
| [5. Finite traces for higher-order calls](paper/finite-traces.pdf) | [LaTeX](paper/finite-traces.tex) |

## Reproduce

Use Python 3.9+, elan with [Lean 4.33.1](formal/lean-toolchain) and
Tectonic 0.17.0 with its default bundle v33. From the repository root run

```sh
python3 -B scripts/check.py
python3 -B scripts/build-paper.py --check
```

The [Lean checker](scripts/check.py) builds without external packages,
runs [examples](formal/Smoke.lean), checks [exact axiom sets](formal/audit.json)
and replays each proof with Lean's kernel, including a fresh replay.
See the [verification log](results/verification.txt).

The [paper build](scripts/build-paper.py) uses only the five LaTeX sources
and [local style](paper/tlca15.sty). It compares every PDF byte for byte.
Omit `--check` to update the PDFs. Use `--cached` offline after the first build.
Each article is standalone. To compile just the main paper, put
`maximum.tex` and `tlca15.sty` together and run `tectonic --untrusted -Z deterministic-mode maximum.tex`
in that directory. The references are in the article. Use the script
above to reproduce the published timestamps and file hashes.

[Proof guide and research status](STATE.md) · [Problem](research/problem.md) ·
[Sources and search limits](sources/README.md) · [Reviews](reviews/2026-12-13.md)
