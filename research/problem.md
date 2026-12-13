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

The [categorical theorem](../formal/P15/Simpson.lean) proves the
requested maximum. The [finite-set instance](../formal/P15/FiniteSets.lean)
also checks Simpson’s finite-set formulation. The [main paper](../paper/maximum.pdf)
describes the argument and its dependencies.
