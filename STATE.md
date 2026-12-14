# State on 14 December 2026

**Both maxima are proved.** [Closed terms](formal/P15/ClosedMaximum.lean)
need only compatibility with applying a fixed closed function.
[Open terms](formal/P15/Simpson.lean) use constructor compatibility
and weakening. Both theorems quantify over consistent equivalences
containing β and stable under type substitution, at every type order.
The [main paper](paper/maximum.pdf) gives two proofs.

- **Independent.** In sections 4–6 and appendices A–D,
  [one finite model per simple judgment and rank](formal/P15/DiagramModel.lean)
  suffices to compare long forms of any length. [One induction](formal/P15/Witness.lean)
  gives finite completeness and the equation-or-separator alternative.
  The [closed bound and abstraction](formal/P15/ClosedTerms.lean)
  then give [both syntactic maxima](formal/P15/Solution.lean).
  Categorical soundness and the theory of a non-preorder identify
  the maximum with Simpson’s equality.
- **Conditional.** Sections 1–3 use just the closed implication from
  contextual equivalence to βη in [Scherer’s Corollary 6](https://arxiv.org/pdf/1610.01213v3#page=12).
  [FromReflection](formal/P15/FromReflection.lean) derives both
  categorical maxima under this hypothesis. The module does not
  import the diagram construction. Neither independent proof uses
  the conditional theorem.

Section 7 explains [executable separation](formal/P15/Searching.lean)
given inequivalence. Section 8 isolates single substitutions and
the precise use of weakening. Section 9 lists the Lean declarations.
The [verification log](results/verification.txt) records the clean
build, dependency checks and both kernel replays. See the
[review and open implementation question](reviews/2026-12-14.md)
and [issue 1](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/issues/1).
This revision is local on `codex/tlca-15-20261214`, based on `4628f9d`.

## Publication history through 13 December

- [x] Published the four [working papers](README.md#working-papers) on public
  `main` at [5efb6ca](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/5efb6caedcbeb0420398d85f4dbead65e4d0c1dd).
  A clean archive reproduced all four PDFs byte for byte. All 17 pages
  were inspected. The remote tree matched the commit and anonymous downloads
  matched the README, source files, style, build script and PDFs.
- [x] Published the revised [constructive paper](paper/constructive.pdf)
  and [LaTeX](paper/constructive.tex) at
  [0dfc32c](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/0dfc32c5b15549e5a6f7a79c6a82007f8baab501).
  This adds the checked row theorem, two arbitrary arguments and the size
  bound. All four PDFs reproduced from that commit. The revised paper
  has six inspected pages, bringing the total to 19. GitHub matched all
  67 tracked files and 17 anonymous downloads byte for byte, including
  every paper source and PDF, the build inputs and the new proofs.
- [x] [Consolidated the four papers](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/f98450020f2159f2b0dc7bbfcb3fac370296c1ba).
  Every PDF matched its clean build. GitHub matched all 63 files and
  17 anonymous downloads. Rechecking found only `main` and no open
  issues or pull requests.
- [x] Published the [long form reduction](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/65f94937eb949ef588431ee6d6bbff0bb3670c4a).
  The four PDFs reproduced from the clean archive, with seven pages in
  the fourth paper. All 71 GitHub files matched the commit, with 26
  anonymous downloads checked against the commit and `main`.
- [x] Published [the Boolean proof and remaining atomic equation](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/c3aaa3cd5c8fcb78a71d84a69adccf0eada17428).
  The fourth paper has ten inspected pages. All four PDFs reproduced
  byte for byte. The GitHub tree matched 78 files. The 33 anonymous
  downloads matched both the publication commit and `main`. Only
  `main` was present, with no open issues or pull requests.
- [x] Published [fresh predicate cancellation and the path criterion](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/920d7cdf8c5c22ea7f5b7c19e3e9aa25b69e440c).
  Paper 4 now has 13 pages. The changed pages were inspected. Pages
  2–9 matched the earlier inspected renders. The clean archive reproduced
  all four PDFs. All 85 GitHub files matched. All 41 anonymous downloads
  matched at the commit and on `main`. The only branch was `main` with no
  open issues or pull requests.
- [x] Published [unrestricted cancellation and the atom case rule](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/5d80bae33bd7b34efdf4588db798721a5030331b).
  The main paper now points to the sole remaining obligation. Paper 4
  has 18 pages. We inspected every changed page and compared the rest
  with earlier renders. The clean archive reproduced all four PDFs.
  GitHub matched all 96 files. The 52 public downloads matched at the
  commit and on `main`, including the proofs, sources and PDFs. Only
  `main` was present, with no open issues or pull requests.
- [x] Published [finite traces and the diagram argument](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/a9c97868298b724a737911deae57fff78f866084).
  We inspected the 11 pages of paper 5. The clean archive reproduced
  all five PDFs, including the unchanged main paper. GitHub matched
  all 107 files. The 63 public downloads matched at the commit and
  on `main`. Only `main` was present, with no open issues or pull requests.
- [x] Published [the structural diagram and block tests](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/c220346393432309df3df4ceff933a611d5b0131).
  All five PDFs reproduced byte for byte from a clean archive. We
  inspected the eight changed pages of paper 5. The other three renders
  matched the earlier inspected pages. GitHub matched all 117 files.
  The 73 anonymous downloads matched at the commit and on `main`. The
  only branch was `main` and no issues or pull requests were open.
- [x] Published [guarded reflection, universal diagrams and the mathematical article layout](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/c264792a89f29432164b97346a156daf1eaf7766).
  The five PDFs reproduced from clean sources. We inspected the 45
  pages, checked 119 PDF URLs and 227 Lean citations. GitHub matched
  126 files and the 82 anonymous downloads matched both the commit
  and public `main`. Only `main` was present, with no open issues or
  pull requests.
- [x] Published [the unrestricted proof and executable separator](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/f02b6d520bbc656818ba5f36275b18256d0911a0)
  on public `main` at `f02b6d520bbc656818ba5f36275b18256d0911a0`.
  The [verification and review record](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/52e63bc05066d983999c24f7cad0c8c1581df54d)
  covers 109 modules, 1594 exact axiom sets, 74 executable checks
  and both kernel replays. The five LaTeX papers reproduced all 50
  pages byte for byte from the release archive. We inspected changed
  pages and compared the others with the earlier renders. All 283
  Lean citations passed the local checks. Of 131 distinct URLs in
  the PDFs, 122 point to files on GitHub. All 122 matched the file
  hashes at their linked revisions. Eight are literature references
  and one links the repository. All 135 GitHub files matched the
  release tree. Anonymous downloads of 91 files matched both the
  commit and public `main`. There was only one branch, with no open
  issues or pull requests. No branch or issue needed cleanup.
  In that edition the categorical comparison was on paper. The separator program
  requires a proof of inequivalence. See the scope notes below.
- [x] Published [the categorical maximum and finite-set corollary](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/9aff351f9a9fcaf87821a0dc52942930313d71ab)
  on public `main` at `9aff351f9a9fcaf87821a0dc52942930313d71ab`.
  The [proof and review revision](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/7cd75a558134ffa320f2c9a511452a3f924adc26)
  records 117 modules, 1664 exact axiom sets, 74 executable guards
  and both kernel replays. The [formal inputs](results/verification.txt)
  are unchanged from `4a32f4768279e9b48a5230507cd4083f80d45e2c`.
  The proof of Simpson’s original maximum is complete in the stated
  formalization. The two reviews are internal AI reviews. The project
  has no GitHub Actions workflows. Both [reproduction commands](README.md#reproduce)
  ran locally with the pinned tools and the cached TeX bundle.
  All five PDFs reproduced byte for byte from a clean archive. The
  52 pages matched inspected renders. The local checks covered 312
  Lean citations. All 130 GitHub file links in the PDFs matched the
  linked revisions. Eight further links cite literature and one
  points to the repository. The GitHub tree matched all 143 files.
  Anonymous downloads of 100 files matched at the commit and on
  public `main`. Only `main` was present. There were no open issues
  or pull requests, so no cleanup was needed. The updated PDF
  SHA-256 digests are
  - [Main paper](paper/maximum.pdf) `05c7783195d28995b37659c038b2f9bdcd4636c0fba461fefdc89298f7909282`
  - [Finite traces](paper/finite-traces.pdf) `b1d690b6e91c30540a476b4ac45534bea6f907e50bfd56755b4731c6f370f9bb`
- [x] Published the [fresh review and closed-term maximum](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/8b54604e6720cd199f7225f76495067ac0f101fd)
  on public `main` at `8b54604e6720cd199f7225f76495067ac0f101fd`.
  Two new internal AI reviewers checked the statement, the original
  proof and the added arguments. They found no gap under the structural
  convention. [Section 8](paper/maximum.pdf) proves the closed version
  and gives a counterexample only when weakening is absent and the
  sole evidence of non-totality may be open. See the [editable source](paper/maximum.tex)
  and [review record](reviews/2026-12-13.md#fresh-review-of-the-statement).
  The original clean replay matched the previous log. The
  [new verification](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/eaab7e27e9f7fedbd859ac1acf065d86fffdd63d)
  passed for 121 modules, 1712 named declarations, 74 executable
  guards and both kernel replays. The clean publication archive
  matched the proof input digest and reproduced all five PDFs.
  We inspected all eight changed pages. The other 46 matched earlier
  renders. The 12-page main PDF has SHA-256
  `69abc0fb96f243b2a4a68c17ce42c02ccb808831a71998a883be4715029cb4ee`.
  We checked 328 Lean citations and verified all 141 distinct GitHub
  file links in the PDFs at their referenced revisions. Of nine
  literature links, eight responded directly. The ACM page returned
  HTTP 403. Crossref confirmed Scherer’s DOI and the linked arXiv
  version was accessible. All 147 files matched the GitHub tree and
  anonymous downloads from `main`. We also verified 29 files at the
  publication commit. Only `main` existed, with no open issues, pull
  requests or GitHub Actions workflows. All builds ran locally.
- [x] Published [the self-contained proof](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/6c0ffe0512dacba01cb04c52a0c4965252f4410a)
  at `6c0ffe0512dacba01cb04c52a0c4965252f4410a`. The [45-page article](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/blob/6c0ffe0512dacba01cb04c52a0c4965252f4410a/paper/maximum.pdf)
  and [LaTeX](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/blob/6c0ffe0512dacba01cb04c52a0c4965252f4410a/paper/maximum.tex) give both the short deduction from
  Scherer’s Corollary 6 and the independent proof of the required
  implication. The other four articles and Lean sources are unchanged.
  Two fresh AI readers reviewed the appendices. Their questions led
  to fuller proofs of guarded transfer, the handling of repeated
  atoms, and the construction of the common finite model. We also
  made explicit how Lean passes through a trace to a valuation.
  No external peer review took place.

  A clean check of the unchanged proof reproduced the
  [verification log](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/blob/6c0ffe0512dacba01cb04c52a0c4965252f4410a/results/verification.txt) byte for byte, including
  121 modules, 1712 exact axiom checks and both kernel replays.
  All 74 executable guards passed. We inspected the main article,
  validated its 158 internal links and checked 512 Lean citations
  across the five papers. All five PDFs reproduced from a clean
  archive. Compiling just the article and style gave the same main
  PDF, with SHA-256
  `d56424fff6564d113d82cc28d57f9bc8ccd1b859be3db6c72b352f93bdfdbff2`.

  GitHub's public tree and all 147 downloads from `main` matched the
  publication. We checked 29 downloads at the pinned commit and all
  205 distinct GitHub file links in the PDFs at their cited revisions.
  Eight literature links responded directly. The ACM page returned
  HTTP 403. Crossref confirmed the DOI and the arXiv copy was accessible.
  Only `main` was present, with no open issues or pull requests.
- **Standing requirement for every later paper update.** Keep the editable
  LaTeX, local dependencies, PDF and README links synchronized. Use the
  bounded build, inspect the result and verify the public GitHub files
  before marking a publication task complete. Keep the status of each
  claim aligned with the Lean evidence. Keep the mathematical article
  format, separate Lean verification sections and existing PDF URLs.

## Repository and proof guide

The five LaTeX files are the editable sources. The PDFs keep their original
paths. The [previous Markdown editions](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/tree/3c65fa449dd31802296832b8a932ebddd3831004/paper)
remain available in Git history. The proof guide below preserves the
implementation references and examples from those editions.

## A test you can do by hand

In a context with variables `y,x : X`, set `X = 1+1`. Write `L = inl ()` and
`R = inr ()`. The closing context `(λy. (λx. [·]) L) R` produces `L` from
`x` and `R` from `y` by β alone. Once a congruence equates the two tags,
a case expression with arbitrary constant branches equates any two terms
of the same type. See [the checked example](formal/P15/Examples.lean).

## Checked results

| Result | Location |
| --- | --- |
| The strong equations hold in every bicartesian closed category, including at 0 and sums with parameters. | [Category laws](formal/P15/Bicartesian.lean), [parameters](formal/P15/Parameters.lean), [denotation](formal/P15/Interpretation.lean), [soundness](formal/P15/CatSound.lean) |
| The theory of one category is total exactly when it is a preorder. Otherwise it equals βη. All-category validity is the maximum. | [Type substitution and consistency](formal/P15/Reindex.lean), [nontrivial model](formal/P15/CodeModel.lean), [categorical theorem](formal/P15/Simpson.lean) |
| All finite sets and functions give the same theory as ground substitutions. | [Finite sets](formal/P15/FiniteSets.lean) |
| Application of fixed closed functions suffices on closed terms. For the bound it suffices to replace one atom in the result type by a ground type at each step. | [Closed relations](formal/P15/ClosedTerms.lean), [closed maximum](formal/P15/ClosedMaximum.lean) |
| Ordinary β is generated by exactly the five contractions. Local compatibility without weakening suffices if some closed pair is unrelated. Non-totality only at open judgments allows a proper extension. | [β audit](formal/P15/Reduction.lean), [open variants](formal/P15/LocalRules.lean) |
| Candidate equations survive closing tests. The candidate needs no η rules. | [Bridge](formal/P15/Bridge.lean), [canonicity](formal/P15/Canonicity.lean), [maximum](formal/P15/Maximum.lean) |
| Finite equality is greatest. Maximum and maximality of βη are equivalent here. | [Separation](formal/P15/Separation.lean), [characterization](formal/P15/Characterization.lean) |
| One ground interpretation works for every long form at a fixed simple judgment and rank. Equality of ranked forms is decidable by comparing diagram reads. | [Rank model and decision](formal/P15/DiagramModel.lean) |
| Ground completeness and the same induction give `Witness.joint`, `Witness.finite` and `Witness.alternative`. | [Ground](formal/P15/Ground.lean), [reflection and separation](formal/P15/Witness.lean) |
| Closed contextual reflection alone implies both categorical maxima. | [Conditional deduction](formal/P15/FromReflection.lean) |
| One common nonempty size per model suffices. The proof splits into two statements. | [Splitting](formal/P15/Split.lean), [transfer](formal/P15/Transfer.lean), [common size](formal/P15/Uniform.lean), [fixed signs](formal/P15/Fixed.lean) |
| A βη equation after type substitution can be recovered given suitable maps for interface atoms. | [Tests](formal/P15/Observations.lean), [logical relation](formal/P15/Parametricity.lean), [syntactic transfer](formal/P15/ChangeTypes.lean) |
| The two branch premises are exactly βη at X replaced by 1 + X and 0. | [Branch equations](formal/P15/BranchInstances.lean) |
| One variable z of type Z and result types built from Z, Booleans and arrows suffice for fixed reflection. | [One atom](formal/P15/SingleAtom.lean), [retractions](formal/P15/LocalRetract.lean), [arrow types](formal/P15/ArrowBasis.lean) |
| Every term at a simple interface has a βη-equal long form. This removes arbitrary intermediate types from the last question. | [Normalization and the final equivalence](formal/P15/LongForms.lean) |
| The atom case rule holds for Booleans in every context. | [Conditional equations](formal/P15/GuardEq.lean), [lifts](formal/P15/GuardedLift.lean), [handling subtypes](formal/P15/Activity.lean), [Boolean proof](formal/P15/BooleanCase.lean) |
| Splits on X with result a different atom Y suffice for this rule. The unrestricted proof below covers them. | [Sum recovery](formal/P15/SumRecovery.lean), [induction on results](formal/P15/AtomicTarget.lean) |
| A fresh Boolean predicate cancels on long forms, and hence at simple interfaces. | [Recording](formal/P15/Tracking.lean), [path equations](formal/P15/Along.lean), [predicates](formal/P15/Seen.lean), [calls](formal/P15/Calls.lean), [cancellation](formal/P15/Cancel.lean) |
| Fixed reflection is equivalent to Boolean reflection in arbitrary contexts and to refuting infeasible paths at simple types. | [Boolean results](formal/P15/BooleanReflection.lean), [path equivalence](formal/P15/Paths.lean) |
| Fresh predicate cancellation and the atom case rule hold for the entire calculus. Maximum is equivalent to fixed reflection alone. | [Atomic terms](formal/P15/Access.lean), [second induction](formal/P15/Robust.lean), [recording](formal/P15/Recorder.lean), [comparison and conclusion](formal/P15/Discharge.lean) |
| Context consistency admits a constructive finite witness, allowing empty atoms. | [Support](formal/P15/Support.lean) |
| A finite search returns a βη proof or an explicit β separator for an open fragment, including covered negations. | [Scope](formal/P15/TwoPoint.lean), [search](formal/P15/Algorithm.lean), [boundary](formal/P15/Boundary.lean) |
| Two distinct decision trees have βη-equal ordinary terms. The link to the published focusing rules needs a mathematical reading. | [Terms](formal/P15/Probes.lean), [focused fragment](formal/P15/Focused.lean), [erasure](formal/P15/Exchange.lean), [names and selector](formal/P15/Labels.lean) |
| Tables of paired constant tests are βη-equal exactly when they agree on every reachable row. | [Joining branches](formal/P15/Gates.lean), [algorithm](formal/P15/ProbeSearch.lean), [row criterion](formal/P15/Rows.lean) |
| Two arbitrary arguments to one fresh observer reduce to three equations. A finite search works for the background and argument types of paper 3, section 4. | [Reduction and search](formal/P15/Pair.lean) |
| With more queries, the smallest model separating a tuple test from constant right has exactly n points at its atom, for every n. | [Size bound and separator](formal/P15/Many.lean) |

In [Examples](formal/P15/Examples.lean), `variablesSeparated` excludes
the example equation for every candidate. In [Labels](formal/P15/Labels.lean)
`Neutral` bounds eligible types. Its full application to the published
rules remains a mathematical check. [Split](formal/P15/Split.lean) proves
`signed_cases` under `InputsIn` and `OutputIn`.

In [Rows](formal/P15/Rows.lean), `Follows` records each pair of replies.
`reachable_iff` characterizes feasibility. `table_iff_rows` and
`table_iff_reachable` give the two criteria, even with repeated domain
types for independent observers. In [Pair](formal/P15/Pair.lean),
`pair_maximum` gives inclusion for every candidate under the fragment's
assumptions. The [executable checks](formal/Smoke.lean) cover both
answers for the example in paper 3, section 4. Search can return
a different separating witness from the worked example.

## The unrestricted question

Let E denote strong βη, F equality in all closed-type finite models, C
contextual equivalence, and G βη after every ground type substitution.
Types include 0, 1, +, ×, → and atoms. Equality is on open judgments.
A candidate is consistent, closed under all simultaneous type substitutions
and a typed congruence containing β. Consistency is the negation of totality.

Lean proves that E is a candidate, E ⊆ F, C = F = G extensionally, and F is
greatest among candidates. Consequently the following claims are equivalent.

- E is greatest among candidates.
- Every candidate extending E is included in E.
- F ⊆ E.
- C ⊆ E.
- G ⊆ E.

All five statements hold. [`P15.Witness.joint`](formal/P15/Witness.lean)
proves `P15.JointReflection` directly. The early bridge
`P15.maximum` has an explicit input `P15.Reflection`. The final theorem
`P15.Diagrams.fullMaximum` has no such hypothesis. It uses the ordinary
strong sum and empty-type equations. [`P15.identification`](formal/P15/Simpson.lean)
proves equality with validity in all bicartesian closed categories.

## Proof audit

[Scherer’s long version](https://arxiv.org/pdf/1610.01213v3) states
C = E in Corollary 6. Two issues affect the route through Theorems 11–13.

1. In `u : (X → 0) → 0` the context is consistent, with no variable
   of type X. The interpretation in Definition 12 gives X no points.
   Now `u (λz:0. z)` proves 0. This invalidates the consistency argument
   in the appendix. Choosing all atoms inhabited also fails for `X → 0`.
2. Take `f : (X → 2) → 2`, `g : (Y → 2) → 2`, `c : X → Y → 0` and
   `z : 1`, with `2 = 1 + 1`. Ask f and g about their respective
   constant left and right functions. The answers `L,R,L,R` cannot
   occur together. A table returning L just there and a table returning
   R everywhere give βη-equal terms. Their saturated trees appear
   distinct under the printed permutation rules. This challenges
   Theorem 13 as stated. The check of the correspondence to the paper
   is manual. Lean checks a local focused fragment, its selector and
   its labelled match permutations, plus the ordinary-term equality.

## What works beyond the bridge

- `Support.find` either gives a term of 0 in the original context or a
  valuation after choosing each atom empty or of a prescribed inhabited
  finite size. This solves context consistency. It does not force a
  requested list of answers from higher-order variables.
- `compareSupports` is complete for the exact `InputsIn U` and `OutputIn U`
  in [TwoPoint](formal/P15/TwoPoint.lean). U lists atoms allowed to be
  empty. Covered negative inputs can have arbitrary domains. Unrestricted
  endomorphism inputs already defeat a uniform two-element test.
- `Probes.compareTables` handles any finite list of independent observer
  variables queried on the two constant predicates, with arbitrary domain
  types and background assumptions. It proves βη equality or constructs
  a separator using only 0 and 1 for atoms. It covers the two trees above.
  [Rows](formal/P15/Rows.lean) proves the exact characterization of
  reachable rows and both directions of the row criterion.
- [Pair](formal/P15/Pair.lean) eliminates one fresh observer from finite
  equality when both programs query it on the same two terms. The three
  resulting equations suffice syntactically. `Probes.comparePair` returns
  a βη proof or a β separator for `InputsIn U Γ` and `OutputIn U B`, where
  B is the argument type. The four Boolean branches may depend on Γ.
- [Many](formal/P15/Many.lean) uses one observer on n-tuples. Its program
  can differ from constant right exactly when the atom admits n distinct
  points. It has an explicit β separator at that size. For n = 3 this
  already defeats the two-point test with four queries.

## A stronger reduction

The [support reduction](paper/support-reduction.pdf) proves the exact statement

```text
Maximum BetaEta ↔ AtomCase ∧ FixedReflection.
```

`AtomCase` allows the removal of separate hypotheses X and X → 0
from two proofs of the same equation. `FixedReflection` settles
contexts where every atom in the context or result has a term or a
refutation. In those contexts only the single common size of inhabited
atoms needs to vary. The other atoms in the interface stay empty. The
size reduction is unconditional. The two proofs appear below.

## Reductions for the unrestricted problem

The theorem `SyntaxRel.maximum_iff_arrow` in
[ArrowBasis](formal/P15/ArrowBasis.lean) gives another exact equivalence.

```text
Maximum BetaEta ↔ TwoInstances ∧ ArrowReflection.
```

`TwoInstances` is equivalent to `AtomCase`. To undo X becoming 1 + X
in the positive branch, use the right injection and the given witness
for the other tag. In the negative branch X and 0 both give a contradiction.
The argument has to work through higher-order arguments and open sums.
The proof compares pairs of observations with the same result type. It
does not assume every open sum has a known tag.

Neither substitution can be used alone. Under a refutation of X the
positive branch proves 0. Under a double negation of X the negative
branch proves 0. Both original contexts have a model separating the
two Boolean tags. The [tests](formal/Smoke.lean) check these failures.

`ArrowReflection` is equivalent to `FixedReflection`. It restricts the
context and result type. It leaves all internal annotations and all
function orders available. The test `λf. f³ z` versus `λf. f z` has an
allowed result type and distinguishes size three from size two.

The next theorem, [`LongForms.maximum_iff_long`](formal/P15/LongForms.lean),
also removes arbitrary intermediate types from the terms under comparison.

```text
Maximum BetaEta ↔ TwoInstances ∧ LongReflection.
```

In `LongReflection`, each function abstracts a variable. A base result
is a tree of Boolean tests. Its leaves are Boolean tags or variables
applied to long arguments. Ordinary Boolean operations use the type
`1 + 1`, including its unit payloads. Both finite equality and the
conclusion still refer to the original full calculus. The proof gives
existence, with no uniqueness or algorithm for equality. For example,
`λb. if b then L else L` and `λb. L` are different long forms and are
βη-equal. The smoke tests check this example.

## Boolean results in every context

[`Guarded.reflect_yes`](formal/P15/BooleanCase.lean) proves that a Boolean
term equals the left tag if it does so after every simultaneous
substitution sending each X to either 0 or 1 + X. The proof uses
conditional equations. When adding a variable of type A makes the
guard left, the proof can ignore an A input in a function or an A
payload of a sum. It needs no proof that A is empty. A finite induction
on subexpressions of context types supplies either a term or that
conditional equation. See sections 8 and 9 of [paper 4](paper/support-reduction.pdf).

This gives `boolean_atomCase` by comparing Boolean tags. It works for
arbitrary contexts. At a sum the tags can now be compared in this way.
Each payload can be compared using a fresh variable as a default.
For a split on X, any equation of result type X already supplies an X.
Induction on the result type gives [`Guarded.maximum_iff_other`](formal/P15/AtomicTarget.lean).

```text
Maximum BetaEta ↔ OtherAtom ∧ LongReflection.
```

## Cancelling a fresh predicate

In [`Tracking.simple_cancel`](formal/P15/Cancel.lean), all context
variables and the result have types built from Z, 2 and arrows.
The compared terms can use the full calculus. In this setting, βη
equality of `k s` and `k t` for one fresh predicate implies `s = t`.
The proof replaces every atom X by X × 2. It uses the second component
to record which variable was called or the answer to a chosen predicate
on an argument. The first component preserves old values, including
those used by nested calls. This lets the proof descend into arguments
without assuming the call was independent of the function being called.

[`Tracking.fixed_iff_boolean`](formal/P15/BooleanReflection.lean) shows
that `FixedReflection` is equivalent to proving all finite Boolean
tautologies in arbitrary contexts. With fixed reflection, split on the
interface atoms and discharge each split by `boolean_atomCase`. In the
other direction we only need the simple case with a term of Z. Test a
pair of terms with a fresh predicate, normalize their Boolean comparison,
then cancel the predicate.

The independent Lean reviewer checked the [formal proof revision](https://github.com/mhenglein/TLCA-15-maximum-consistency-finite-sums/commit/16dde0331eba3d123d1c51d6dca6a11a8f2ad8c9).
The reviewer confirmed that `simple_cancel` requires neither a point
nor finite equality. `TreeReflection` and `PathReflection` do require
a point. The reviewer also checked that `split_many` allows every
extended context at the fixed result type and that the repaired
`index_inj` no longer uses choice. This was an internal AI review.
See [the mathematical review and verification](reviews/2026-12-13.md).

Combining the earlier reductions, [`Tracking.maximum_iff_paths`](formal/P15/Paths.lean) gives

```text
Maximum BetaEta ↔ OtherAtom ∧ PathReflection.
```

In `PathReflection` the context is simple and has a term of Z.
A path requires specified Boolean answers to finitely many variable
calls with long arguments. If the required answers are impossible
in all finite interpretations, the path test is provably right.
For example, the [tests](formal/Smoke.lean) require `k (f³ z)` to be
left and `k (f z)` right. This fails at two points and works at three.

## Unrestricted cancellation and AtomCase

[Paper 4](paper/support-reduction.pdf), sections 14–18, proves
[`Tracking.cancellation` and `Tracking.atomCase`](formal/P15/Discharge.lean).
The proof has no restriction on the original context or the result.
It uses two separate inductions.

1. A [path](formal/P15/OnPath.lean) can select a sum tag. Add a fresh
   variable of that side as a [payload default](formal/P15/Payload.lean).
   Join the two extended branches by sum η. This works even without
   a default of either type in the original context. The [laws](formal/P15/World.lean)
   of this construction [lift through types](formal/P15/Computable.lean)
   and are [preserved by substitution of good terms](formal/P15/Fundamental.lean).
   Apply this first to [coverage](formal/P15/Access.lean). Each atomic
   term has a finite tree of such splits. On each possible leaf it
   equals a variable followed by applications and projections.
2. Apply preservation again to [robustness](formal/P15/Robust.lean).
   This says a fresh predicate can be cancelled against any other term
   after renaming and refining the path. Cover the other term by step 1.
   At two variable accesses, [record](formal/P15/Recorder.lean) a
   separate label for each product or sum field. Follow the
   [eliminations](formal/P15/Route.lean) and [read the labels](formal/P15/Readout.lean).
   Different heads or fields make the path impossible. Matching
   applications allow testing the arguments. Only the arguments
   on the first side need robustness, supplied by induction on type.

The [Boolean proof](formal/P15/BooleanCase.lean) gives `k s = k t`
for a fresh predicate after removing the two hypotheses. Cancellation
recovers `s = t`, including `OtherAtom`. The [tests](formal/Smoke.lean)
use a result of type Y with two observers whose mixed replies would
require both X and a refutation of X.

## Finite traces

[Paper 5](paper/finite-traces.pdf), sections 1–3, gives a second
[checked equivalence](formal/P15/TraceCriterion.lean). Together with
the [atom case result](formal/P15/Discharge.lean) it gives

```text
Maximum BetaEta ↔ FixedReflection ↔ PathReflection ↔ TraceReflection
```

Give each variable [rows](formal/P15/Samples.lean) specifying tests on
each input and the required reply. If replies differ, some input must
give opposite results at the same tuple of named probes. The
[valuation construction](formal/P15/Realization.lean) turns compatible
rows into total functions simultaneously. Even when a query mentions
the variable being queried, the update stabilizes by type height.

An [accepting trace](formal/P15/Traces.lean) yields a model. Conversely
we can [name all the values](formal/P15/FinitePool.lean) in a given
model at all needed types. The [full tables](formal/P15/FullRows.lean)
are compatible. This gives an accepting trace whenever a long Boolean
form evaluates to the left tag. The [tests](formal/Smoke.lean) use two
rows for the same higher-order variable in a nested call.

## Finite diagrams

[Sections 4–6](paper/finite-traces.pdf) now use keys independent of
the chosen answers. A diagram assigns one bit to each Boolean key.
At the atom a key is its own output. A table for a function has
one entry per string of new bits when we add a formal argument.
This avoids indexing the type of the table by an earlier diagram.

1. A [world](formal/P15/Faces.lean) has a finite set of typed names.
   Injections preserve the [distinction](formal/P15/FreeBits.lean)
   between old and new keys. Bit strings on two faces can be combined
   when they agree on the common coordinates.
2. [`lift_shared`](formal/P15/Cubes.lean) discharges the `Join` and
   `Intersect` requirements of [`Descent.tables`](formal/P15/Descent.lean)
   for these strings. Function tables therefore preserve intersections.
   The same proof works for [rank changes](formal/P15/RankLinks.lean).
3. A [key](formal/P15/TypedKeys.lean) pairs a head name with a tuple
   of input tables. [`step`](formal/P15/KeyTower.lean) embeds all
   earlier keys in the next rank, preserving each nullary head.
   [`Tower.mixed`](formal/P15/MixedRanks.lean) gives the intersection
   of two faces at the lower rank, even when both names and rank vary.
4. [`Face.extension`](formal/P15/Amalgamation.lean) combines any finite
   list of diagrams agreeing on pairwise intersections. The tests cover
   three inherited answers and a conflicting request. [`least` and
   `Least.map`](formal/P15/LeastNames.lean) identify the least set of
   names needed for a key or table. We may require the set to include z.
   Embedding into a larger world or rank preserves this set.
5. The [block tests](formal/P15/BlockTests.lean) read nested function
   tables on a single diagram over all the binders. For any fixed
   starting diagram, two distinct tables disagree on some extension.
   Conversely any prescription of outputs on these extensions gives
   a unique table. Reading a lifted table agrees with restricting the
   diagram and lifting the output.

## Uniform representation

The [ranked forms](formal/P15/Ranked.lean) are witnesses for the
long forms from paper 4. A head takes its arguments one rank lower.
Every long form has such a witness at every sufficiently large rank.
The value of a witness on a diagram is preserved by embeddings of its
assigned names and by raising the witness and extending the diagram.

[`uniform` and `represent`](formal/P15/Representation.lean) are joint
inductions. At each rank every structural key has a representative
call that produces that key independently of the bits. A Boolean
query can still get different answers on different diagrams. At the
same rank, every assignment of tables to diagrams has a single long
term realizing it. The variables must cover all names and the world
and result must have simple types. The result concerns the auxiliary
tables in section 4. It gives no definability claim for all functions
on a finite set. The example in [Smoke](formal/Smoke.lean) proves
the exclusive-or term realizes the requested table at rank zero.

## From agreement on diagrams to βη

[Head equality](formal/P15/HeadEquality.lean) uses the injective
assignment of variables to names. Equal keys give the same head.
Equality one rank lower deals with the argument tables.

[Finite splits](formal/P15/DiagramCover.lean) test one uniform
representative for every Boolean key. If the new answers conflict
with the previous rank, use an auxiliary extension of the previous
diagram to equate the two representatives. Their opposite answers
make the current guard impossible. No realizability of the conflicting
diagram is used.

[Guarded reflection](formal/P15/GuardReflection.lean) uses the splits
under a fresh binder. Disagreement with the old bits forces opposite
tags on a weakened call. When the bits agree, equal tables give equal
body readings on the new diagram. Lean proves `reflect_all` for
all ranks, simple worlds and bijective naming, with explicit rank
witnesses for both terms.

[Diagram acceptance](formal/P15/Accepting.lean) proves that every
ranked Boolean long form has a βη refutation or an accepting diagram.
An accepting trace implies the existence of an accepting diagram at
each available rank. For maximum it suffices to reverse this implication
for paths in simple contexts with a term of Z. The conclusion asks for
one compatible trace of the path. It need not realize every diagram bit.
Section 11 of paper 5 proves this implication in greater generality.

## Fresh names

For a bound `k`, [binary tests](formal/P15/Coordinates.lean)
distinguish any set of at most `k` old names. One coordinate per
ordered pair suffices. Using those tests, [`Colours.extend`](formal/P15/Colours.lean)
constructs a new name of any given type. We can prescribe the colour
of every subset formed by this name and some of the old names.
The new name determines the colour on all those subsets. No other
name can do so. The tests also cover adding the very first name.

## A single diagram for all bounded extensions

The [decoder](formal/P15/Decoder.lean) reads a key at its least set
of names. A name in that set can supply the answer if it dominates
the others and gives them distinct codes. When it does, taking a
larger set on which it still works gives the same answer.

The [finite construction](formal/P15/Network.lean) stores an entire
diagram on a finite set of typed bit vectors. The new name has a
reserved place. The selector bits distinguish all earlier names before
we choose the diagram to store. This order removes the need to sort
subsets of the names. The proof applies to every finite family with the
intersection property in [Faces](formal/P15/Faces.lean).

[Extensions](formal/P15/Extensions.lean) proves the result persists
at lower ranks. We can embed any context diagram and extend an existing
embedding by a whole block of binders. The final size must be at most
the chosen bound plus one. The finite alphabet must supply the requested
types. The test cases cover the empty old world and one common rank-one
diagram for all assignments to a two-variable context.

## Comparing two reads in one model

The main proof uses [`Diagrams.realize_rank`](formal/P15/DiagramModel.lean).
Fix a simple context Γ, simple result A and rank n, including zero.
One ground assignment M suffices. Each diagram b has a valuation
at which equal semantic values imply equal reads at b for **all**
forms with rank witnesses at n. A valuation can depend on b.

First take rank N = n + 1 and impose a cost bound r on the forms.
Put s = |Γ| + r. Include subexpressions of **both Γ and A** in
the alphabet so that we can test arrow results even at the empty
context. Let H bound one plus their heights. Use 2s + H as the
extension bound. Interpret Z by a nonempty finite type with distinct
codes for the rank N atomic keys of the large world.

1. A [match](formal/P15/Matching.lean) tests a semantic function at
   every fresh extension of its small context. The function's result
   must match the corresponding table entry. This property persists
   when the context grows inside the large world.
2. Compare two matches of the same value on the [union](formal/P15/UnionFacts.lean)
   of their images. At most 2s names occur there. Testing an argument
   uses at most its arity in fresh names. Every fresh bit string can
   be tested, so the two lifted tables coincide.
3. [Finite search](formal/P15/MatchingSearch.lean) recognizes rank N−1
   input tables by matching their raises at rank N. The
   [uniqueness argument](formal/P15/SemanticInputs.lean) makes the
   semantic head well defined. It returns a default on unrecognized
   inputs. [Build all heads](formal/P15/SemanticModel.lean) by type
   height. A test only uses names at smaller heights.
4. [Simulate the term](formal/P15/Simulation.lean) by induction on
   node count. Raising an argument witness leaves the count unchanged.
   The argument is smaller than the application. At a binder the
   extra name consumes one unit while the body is smaller by one.
   Both terms match at the same valuation. Uniqueness of a matching
   table for a given value gives `realize_bounded`.

To drop the cost bound, use [representation](formal/P15/Representation.lean)
at rank n. There are finitely many functions from diagrams to tables.
Take a common cost bound for representatives by induction on that
finite list. Replacing a term preserves its reads, hence its βη class
by `reflect_all`. Extend b to rank N and raise both representatives.
Their costs are unchanged. The higher comparison and injectivity of
rank extension give the original comparison. Consequently agreement
at all valuations for M implies βη by `Diagrams.bounded_complete`.

Conversely βη implies equality of reads at every diagram by soundness
at these valuations. `Diagrams.decideRanked` compares the two functions
on diagrams directly. It needs neither a cost bound nor a model as
input. [Paper 5, section 11](paper/finite-traces.pdf) treats the earlier
Boolean case. The [trace consequence](formal/P15/Solution.lean) gives
`DiagramAcceptance` and `FixedReflection` separately. The proposal in
section 11.4 of paper 5 remains unverified and is unnecessary here.

## Constructive separation

[`Witness.reflect`](formal/P15/Witness.lean) carries a fixed proposition
P through the reductions. For each ground substitution require either
a βη equation at that instance or P. In the simple case normalize the
two terms and choose a common rank. Apply the hypothesis at the single
model above. A ground equation there gives equality of the long forms.
Otherwise we have P. Local retractions, abstraction, signed recovery
and the atom case rule extend this alternative to every judgment.
Taking P false gives joint reflection and hence finite completeness.

Take P to be the existence of a separator for the original pair.
At each ground substitution, the finite search either gives that
separator or establishes the instance by ground completeness. This
proves `Witness.alternative` in `Prop` without classical choice.
`Witness.positive` and `Witness.collapse` follow. The tests unpack the
existence of the hole and check both β conversions explicitly.

## Executable search

[`Searching.separator`](formal/P15/Searching.lean) tries all masks of
the atoms in the context and result at successive common sizes
0, 1, 2, … . A mask chooses which atoms to send to 0. At a given
size each trial returns a separator or a proof of agreement. A
separator from `Witness.positive` proves that some stage succeeds.
Use the sum of the types in its assignment on the listed atoms with a
spare unit. A finite enumeration of this sum gives a sufficient size
by two uses of transfer. This bound is used only to prove termination.

The [tests](formal/Smoke.lean) check four returned sizes. The contexts
X → 0 and (X → 0) → 0 distinguish the two tags at sizes zero and one
respectively. Two variables need size two. The terms f³ x and f x
need size three. The tests evaluate the returned contexts on both
terms for the empty, double-negated and iteration examples. Each
gives the left tag on the first term and the right tag on the second.

## From syntax to Simpson’s categorical equality

The [structure](formal/P15/Bicartesian.lean) specifies a category
with chosen products, coproducts, terminal and initial objects and
exponentials. Its fields do not mention the term language.
An assignment sends each atom to an object. The empty context
denotes 1. Each new variable extends the product on the right.
An open term is an arrow from this product to its result object.
The proof compares arrows directly, without assuming global points
detect equality.

Fix one category D. Its theory quantifies over **every** assignment
of objects to atoms. Interpreting a type substitution changes the
assignment, including in the source context. This gives typical
ambiguity. If D equates the two variables of an atom interpreted
as Y, precompose the projections with the tuple `⟨⟨!,g⟩,f⟩` for
arbitrary arrows f,g from X to Y. This forces f = g. Conversely
every preorder equates all parallel arrows. So for any non-preorder
the theory qualifies as a candidate. The previous syntactic maximum
bounds it from above and categorical soundness bounds it from below.

The small [code model](formal/P15/CodeModel.lean) has all functions on
the sets denoted by type codes with empty atoms. Its two injections
differ. Lifting codes and functions independently gives one such
example at every pair of universe levels. This suffices to identify
universal validity. The separate [finite-set category](formal/P15/FiniteSets.lean)
allows arbitrary small types admitting a bijection with some `Fin n`.
`finiteSets_ground` identifies its theory with `FiniteEq` by comparing
both to strong βη. The model permits arbitrary finite sets, including
the empty set.

For an unequal pair, `uniform_separation` gives a ground substitution M
that works simultaneously in all non-preorders. If the two arrows
agreed under the assignment interpreting M, substituting and plugging
the same closing context would equate the closed Boolean tags. Their
denotations are independent of any auxiliary atoms. This would make
the entire theory total. `Separator.distinguishes` applies this
argument to the [actual search certificate](formal/Smoke.lean).

## Which congruence is intended?

Problem 15 leaves the context implicit. The structural theorem uses
weakening, which allows a judgment to gain an unused variable. By
`Local.consistency` a structural theory is non-total exactly when
some closed pair is unrelated. The proof uses the two Boolean tags
and β alone. For a relation on closed terms, `Closed.nontotal_iff`
proves the same equivalence without any context rules.

[`Closed.maximum_of_finite`](formal/P15/ClosedTerms.lean) applies
the type substitution directly to a closed equation. A closed
function can distinguish different ground values by β, so related
terms agree at every ground instance. The closed competitor never
has to relate open terms. `Local.abstract_all` binds variables in
the open competitor. Only βη has to undo those abstractions.

[`Closed.descend`](formal/P15/ClosedMaximum.lean) also gives a stronger
upper bound with just one replacement at a time. Only atoms still
in the result type need to be selected. Each replacement acts
everywhere in the terms. The final ground assignment absorbs the
earlier steps, including all annotations, by `Closed.absorb`.
This variant reuses `Closed.agree` and `Witness.finite`.

With local constructor rules alone, abstract all free variables.
An unrelated closed pair still suffices. Without that requirement,
equating every closed pair and using βη in nonempty contexts gives
`Local.boundary`. This relation identifies the two closed tags but
distinguishes them under a variable of type 1. It fails weakening.

## Scope and further work

No Lean obligation remains for Simpson’s categorical maximum under
either of the stated conventions on typed congruences. Lean uses
natural numbers as atom names and works at each pair of object and
arrow universe levels with chosen structure.

**Open implementation question.** Can [`LongForms.normalize`](formal/P15/LongForms.lean)
return an equivalent term, a rank bound and [`Ranked`](formal/P15/Ranked.lean)
data at every simple interface? This would let `decideRanked` accept
unnormalized inputs there. A general executable procedure would
also have to implement the reductions to such interfaces. The
[size bound](formal/P15/Many.lean) rules out a single fixed finite
size for all terms. The correspondence of the focused example to
the full published rules remains a manual question, independent of
both maxima. We have no external peer review.

The source search is bounded. See the [search record](sources/README.md).
The later categorical notes repeat the finite completeness result.
The search found no prior exact Lean proof to replay and no published correction
addressing these examples.
