# TLCA 15 · Maximum consistency with finite sums

[Main paper](paper/maximum.pdf) · [LaTeX](paper/maximum.tex) ·
[Lean proof](formal/P15/Solution.lean) · [Reproduce](#reproduce)

**Yes.** In [Simpson’s Problem 15](https://tlca.di.unito.it/opltlca/opltlcasu22.html),
equality in all bicartesian closed categories is the **greatest** consistent
typed congruence containing β and preserved by type substitution. Every
competitor is included, even one that omits η. Lean proves this at every
type order with functions, finite products and sums, including 0 and 1.

| Which terms does the competitor compare? | Required compatibility and consistency | Lean theorem |
| --- | --- | --- |
| Closed terms only | Applying a fixed closed function preserves the relation. Some closed pair is unrelated. | [`P15.Closed.simpson`](formal/P15/ClosedMaximum.lean) |
| Open judgments | Constructors and weakening preserve the relation. Some judgment has an unrelated pair. | [`P15.simpson`](formal/P15/Simpson.lean) |

## How the proof works

Suppose a competitor equates two variables `x,y : X`. Substitute
`1 + 1` for `X` and bind the variables to opposite tags. The resulting
equation identifies the tags by β. Applying `λb. if b then s else t`
would now equate any two closed terms of the same type.
[Lean checks the example](formal/P15/Examples.lean).

The [shared argument](formal/P15/ClosedTerms.lean) starts with closed
terms. At a ground type a closed function can distinguish any two
different values. Hence related terms agree after every ground type
substitution. To handle open equations, abstract all free variables,
apply the closed bound and undo the abstractions in strong βη.

**Where weakening matters.** It lets the competitor carry an equation
into a context with a fresh, unused variable. Thus equating the closed
tags collapses every context. Without weakening, an unrelated closed
pair still suffices. Allowing all closed pairs to be related gives a
[proper extension](formal/P15/LocalRules.lean) that uses βη in every
nonempty context. Section 8 also shows why replacing one atom at a
time in closed equations suffices.

## Two ways to finish

**Independent proof.** Sections 4–6 and the appendices prove that
finite agreement implies strong βη. [One finite interpretation](formal/P15/DiagramModel.lean)
works for all long forms at a fixed simple context, simple result type
and rank bound. Simple types use one atom, `1 + 1` and arrows. Rank
measures nesting of calls inside arguments. The proof compares both
terms in that model, even when they return functions.
The [atom case rule](formal/P15/Discharge.lean) and
[one induction](formal/P15/Witness.lean) extend the result to
arbitrary types and also give an equation or a separating test.

**Deduction from Scherer.** Finite agreement implies that every
closing Boolean test gives the same answer. Sections 1–3 and
[`simpson_of_closed_reflection`](formal/P15/FromReflection.lean)
use only the implication from contextual equivalence to strong βη
on closed terms in [Scherer’s Corollary 6](https://arxiv.org/pdf/1610.01213v3#page=12).
The independent proof assumes none of that result. The
[separation audit](paper/separation-audit.pdf) identifies a gap in the
appendix proof of Theorem 11 and a conditional objection to Theorem 13
that depends on the permitted permutations. Neither refutes Corollary 6.

[Categorical identification](formal/P15/Simpson.lean) gives the same
equations in every non-preorder, including [finite sets](formal/P15/FiniteSets.lean).
Simpson proposed this formulation. [Tabatabai’s Corollary 7.2.14](https://arxiv.org/pdf/2408.09488v2#page=97)
derives it from finite completeness. We make no priority claim.

## What runs

- [`Diagrams.decideRanked`](formal/P15/DiagramModel.lean) decides equality
  given two long forms with witnesses of a common rank in a simple context.
- [`Searching.separator`](formal/P15/Searching.lean) computes a ground
  substitution and closing test given a proof of inequivalence.
  The [tests](formal/Smoke.lean) find examples at sizes 0, 1, 2 and 3.
- The general alternative lives in Lean’s `Prop`. [Normalization](formal/P15/LongForms.lean)
  proves an equivalent long form exists. Computing one with its rank
  witness from arbitrary syntax at a simple interface remains open here.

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
checks proof dependencies and [exact axiom sets](formal/audit.json), and
runs both kernel replays. See the [verification log](results/verification.txt)
and [review](reviews/2026-12-14.md). The reviews are internal AI reviews.
There has been no external peer review.

The [paper build](scripts/build-paper.py) compares all five PDFs byte for
byte. Omit `--check` to update them. Use `--cached` offline after the
first build. Each article needs only its LaTeX source and the
[local style](paper/tlca15.sty).

[Proof guide](STATE.md) · [Problem and attribution](research/problem.md) ·
[Sources and search limits](sources/README.md)
