# TLCA 15

[Alex Simpson, Problem 15 (1995)](https://tlca.di.unito.it/opltlca/opltlcasu22.html)
asks for a greatest element. In simply typed lambda calculus with atoms,
arrows, binary products and sums, terminal 1 and initial 0, take the
congruences on parallel typed terms containing beta conversion, stable under
all simultaneous substitutions of types for atoms, and different from the
universal relation. Is equality in all bicartesian closed categories the
greatest of these?

The weaker question only considers extensions of that equality. A proof of
the main inclusion may use beta conversion inside the candidate congruence.
It may not assume that the candidate contains eta or commuting conversions.

The question leaves the context implicit. We check both ordinary
structural judgments and the closed-term convention used in
[Simpson’s earlier work, Section 5](https://www.pure.ed.ac.uk/ws/portalfiles/portal/12417852/download.pdf#page=10).
In the latter case only application of a fixed closed function is needed.
Here the language includes finite sums and the competitor need only
contain beta. These are changes from the earlier paper.

## Proof route, 13 December 2026

1. Make closing contexts and type substitutions explicit. Prove that a
   candidate identifies only contextually equivalent terms, first assuming
   beta canonicity for closed Booleans. Case elimination should derive
   universal collapse from identifying the two tags.
2. Prove beta canonicity directly by a logical relation. Check the candidate
   conditions for strong beta-eta. Prove soundness using sets.
3. Compare the exact outstanding implication with Scherer, Corollary 6.
   Investigate a constructive finite interpretation route. Track separately
   the fully formalized results and the results using published proofs.
4. Check exact axioms, replay from a fresh build, review the wording,
   quantifiers and proofs independently. Publish checked sources and papers in the project repository.
5. Interpret open terms as arrows in arbitrary bicartesian closed
   categories. Prove that each non-preorder gives a candidate. Use the
   syntactic maximum and soundness to identify the two theories.
6. [Check beta directly](../formal/P15/Reduction.lean). Prove the
   [closed maximum](../formal/P15/ClosedMaximum.lean) and test the
   [effect of dropping weakening](../formal/P15/LocalRules.lean).
   If consistency may be witnessed only on open judgments, dropping
   weakening allows a proper extension of categorical equality.

The [categorical theorem](../formal/P15/Simpson.lean) proves the
requested maximum. The [finite-set instance](../formal/P15/FiniteSets.lean)
also checks Simpson’s finite-set formulation. The [main paper](../paper/maximum.pdf)
includes the full proof. Sections 1–3 show the short argument from
Scherer’s Corollary 6. Sections 4–6 and the appendices establish the
same upper bound independently of Scherer’s canonicity argument.
To compile the [LaTeX](../paper/maximum.tex), place
[the shared style](../paper/tlca15.sty) beside it.
