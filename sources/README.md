# Sources and search record

Read on 13 December 2026. Third-party PDFs are excluded from Git.
[SHA-256 digests](SHA256SUMS) identify the exact bytes read.
With the six PDFs saved locally under the listed names, run
`shasum -a 256 -c SHA256SUMS` from this directory. They are unnecessary
for the Lean checks.

1. Alex Simpson, [TLCA Problem 15](https://tlca.di.unito.it/opltlca/opltlcasu22.html),
   posed in 1995. [Print version](https://tlca.di.unito.it/opltlca/problem15.pdf)
   in `problem15.pdf`. The HTML version gives the main and weaker questions
   separately. Its status predates the paper below.
2. Gabriel Scherer, [Deciding equivalence with sums and the empty type](https://arxiv.org/abs/1610.01213v3),
   [long version, 8 November 2016](https://arxiv.org/pdf/1610.01213v3)
   in `scherer-v3.pdf`. [POPL 2017 record](https://doi.org/10.1145/3009837.3009901).
   The numbering and critique here refer to the long version linked from
   [the author's publication list](https://gallium.inria.fr/~scherer/publications).
   See §1.4, Figures 1-2 and Definitions 1-9 for the calculus. See Figures
   4-8, Definitions 10-13, Theorems 11-13, Corollaries 5-8 and the appendix
   proofs for the canonicity argument. §7.1 explicitly mentions Problem 15.
3. Gabriel Scherer, [Which types have a unique inhabitant? Focusing on pure program equivalence](https://gallium.inria.fr/~scherer/phd_thesis/scherer-thesis.pdf),
   2016 thesis, updated 7 November 2016, in `scherer-thesis.pdf`.
   §3.2.2 discusses categorical equality. Chapter 11 develops saturation.
   §14.1 treats a semantic proof as future work. That passage predates
   arXiv v3. It does not withdraw the POPL result.
4. Gabriel Scherer and Didier Rémy, [Which simple types have a unique inhabitant?](https://gallium.inria.fr/~scherer/research/unique_inhabitants/jfp.pdf),
   10 August 2016 draft in `scherer-remy-draft.pdf`, especially pp. 63-64
   on adequate selection. This is earlier work on unique inhabitants.
   Gabriel Scherer's [March 2017 talk](https://gallium.inria.fr/~scherer/research/canonical-forms/finite-sums-empty-long-talk.pdf)
   is in `scherer-talk.pdf`.
5. Amirhossein Akbar Tabatabai, [An introduction to categorical proof theory](https://arxiv.org/pdf/2408.09488v2#page=95),
   24 March 2025 version in `tabatabai-v2.pdf`. Theorem 7.2.9 credits Scherer
   with finite completeness. Corollary 7.2.14 extends the result to
   non-preorders via Lemma 7.2.13. The text credits the idea to Simpson.
   Theorem 7.2.9 is invoked without a separate proof of finite completeness.
6. [FrontierFormal](https://github.com/Linyxus/frontier-formal/tree/2b5b0640169b996ace7b726dc29dade9119e418f/tasks/lean4/sums-finite-completeness),
   revision `2b5b0640169b996ace7b726dc29dade9119e418f`. Its
   [instructions](https://github.com/Linyxus/frontier-formal/blob/2b5b0640169b996ace7b726dc29dade9119e418f/tasks/lean4/sums-finite-completeness/instruction.md)
   leave both soundness and completeness as proof tasks. The
   [repository description](https://github.com/Linyxus/frontier-formal/blob/2b5b0640169b996ace7b726dc29dade9119e418f/README.md)
   limits reference solutions to smoke tests. None of this code is imported.

## Closed equations in paper 1

Alex K. Simpson, [Categorical completeness results for the simply-typed
lambda-calculus](https://www.pure.ed.ac.uk/ws/portalfiles/portal/12417852/download.pdf),
1995. Section 2 fixes the language and notation for closed terms.
Section 5, just before Theorem 3, tests congruence by application of a
fixed closed function, consistency by an unrelated closed pair and
typical ambiguity by arbitrary simultaneous type substitution.
The earlier language has no coproducts. Its base type named 0 is
an atom. That theorem assumes βη. Problem 15 adds finite sums,
including the initial object, and asks about competitors containing β.
Our closed proof uses the earlier convention with the Problem 15
language and hypothesis. It does not reconstruct Simpson’s quotient
argument. We consulted the linked copy online, separately from the
six local PDF digests.

## Background for paper 4

Andrew M. Pitts, [Parametric polymorphism and operational equivalence](https://doi.org/10.1017/S0960129500003066),
MSCS 10 (2000), develops a closure construction for syntactic logical
relations. Paper 4 uses paired observations for open βη equations.
The Lean definitions and reduction proofs here are independent.

Thorsten Altenkirch, Peter Dybjer, Martin Hofmann and Philip J. Scott,
[Normalization by evaluation for typed lambda calculus with coproducts](https://lics.siglog.org/2001/AltenkirchDybjerHof-NormalizationbyEval.html),
LICS 2001, address strong binary sums. Our `LongForms.normalize` covers
arbitrary internal types at a simple interface and proves only existence
of a representative. We use no decision procedure from the literature.

## Background for paper 5

Andreas Blass and Benjamin Rossman, [Explicit graphs with extension
properties](https://sites.lsa.umich.edu/ablass/wp-content/uploads/sites/1471/2025/10/k-extension.pdf),
pp. 3–5, use selected binary coordinates to distinguish small sets of
vertices. The finite construction in sections 9–10 of paper 5
uses this idea with colours on subsets, typed names and a rule for
choosing which name determines the colour. Lean checks the fresh name
lemma and its [application to diagrams](../formal/P15/Solution.lean).
Section 11 of paper 5 keeps an earlier proposal to assemble rows at
several ranks. Only that alternative remains provisional. We consulted
the linked text online. It is outside the six local PDF digests.

## Scope of the checks

I searched public web sources for the paper title, finite completeness,
bicartesian closed categories, typical ambiguity, errata, corrections,
counterexamples and 2025-26 formalizations. I checked the author's list,
the long paper, the thesis, the related selection draft and the later
categorical notes. I found no correction that addresses the two examples.
The ACM endpoint was unavailable on direct web opening. The local paper
is the author's arXiv text.

Bounded GitHub searches used one page of at most ten metadata hits per query.
Repository searches for bicartesian closed in Lean, Scherer plus finite
model in Lean, and TLCA plus finite sums yielded no exact candidate.
The first code searches for the arXiv number, title, “typically ambiguous”
and “bicartesian closed” in Lean gave respectively 0, 0, 4 and 3 hits.
The last set included FrontierFormal. Further searches for
`sums-finite-completeness`, `Sums.Equivalence`, Scherer with sums,
TLCA with Simpson, and βη with finite sets gave 4, 1, 5, 1 and 1 hits.
I inspected the benchmark instructions and a false-positive provenance file.
None of these pages reached the ten-item cap. There was no continuation
indicator. Results depend on indexing. This is not a proof of absence,
a survey of unpublished work, or a priority claim.
