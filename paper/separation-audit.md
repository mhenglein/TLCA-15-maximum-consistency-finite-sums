# Two tests of the proposed separation proof

**Assessment.** In the long version of
[Gabriel Scherer’s paper](https://arxiv.org/pdf/1610.01213v3),
Corollary 6 has exactly the strength needed for the
[maximum argument](maximum.md). I cannot justify importing that corollary
as a proved lemma. The first test below breaks a consistency argument.
The second appears to contradict the stronger intermediate claim in
Theorem 13 under the printed rules. It leaves Corollary 6 open in this
development. A different proof of the corollary could still succeed.

This audit refers to the author's arXiv v3. See the
[source record](../sources/README.md) for editions and other work checked.

## 1. Where the argument needs a model

In a saturated form a common group of let bindings records observations.
Inverting a sum then branches on its tag. A difference in two such forms
can be traced to two different positive answers in one shared branch.
[Figures 5–8 and Definitions 10–13](https://arxiv.org/pdf/1610.01213v3)
specify the forms, equivalence and constraints on the branch.

Definition 12 chooses a ground type N(X) having one point for each
variable of atomic type X at this source of inequality. Theorem 11 seeks
to preserve a *syntactic inequivalence judgment*. Its source includes
the side condition that the context does not prove 0. The subsequent
argument removes functions, then invokes canonicity for closed functionless
types. Theorem 12 needs consistency and valid constraints to realize a
path. Theorem 13 concludes that distinct saturated forms with positive
atoms, starting with empty old context, can be separated.

Two obligations must be kept apart.

- A valuation of the source context must exist.
- It must also respect the equations recording the selected observations
  and the branch taken for each sum.

A successful check of the first obligation need not establish the second.

## 2. Consistency can be lost

Take one positive atom X. Write ¬A for A → 0. Consider

```text
u : ¬¬X  ⊢  L, R : 2.
```

The context is consistent. In the model X = 1 take `u = λk. k ()`.
It has no variable x : X. In fact it has no term of X, as can also be
seen in a two-world intuitionistic model where X first becomes true at
the second world. The absence of a *variable* alone suffices for the count.

For the focused reading let ↑N denote the positive shift of a negative
formula N, and ↓P the negative shift of a positive formula P. Use
`B = ↑1 + ↑1`. Take the initial positive hypothesis
`u : ↑(↑(X → ↓0) → ↓0)`, empty old context, and goal `↓B | ∅`.
The first saturation step has u as a new negative hypothesis. The only
possible observation ending in a shifted positive result would have to
apply u to a proof of X → 0. Such a proof in this context would contradict
the model X = 1. The empty selection is therefore valid. Use the empty
simultaneous binding, enter the next phase with no new variables, and
choose either injection with payload (). This puts the difference at an
immediate positive answer. No atomic name has been introduced.

The prescribed model is N(X) = 0. In the new context the term
`u (λz:0. z)` proves 0. The two answers become βη-equal by empty η.
No closing valuation exists there. The subproof replacement argument in
the appendix proof of Theorem 11 deals with newly inhabited atoms. It
does not undo the use of emptiness under a binder. Here no atom was made
inhabited at all. The new argument to u only became available after X
was replaced by 0.

This is a failure of that particular model, with an easy repair for this
pair. Setting X to 1 and using the displayed u gives a closing context.
Conversely `v : ¬X` admits no valuation at any inhabited X. Assigning
every unnamed atom a spare point fails in the other direction.

[Examples.lean](../formal/P15/Examples.lean) verifies the consistency,
absence of an X variable, collapse in the chosen model and both opposite
choices of support. [Support.lean](../formal/P15/Support.lean) proves the
general repair for context consistency.

## 3. A jointly impossible set of observations

Take two distinct positive atoms X and Y. The ordinary context is

```text
f : (X → 2) → 2      g : (Y → 2) → 2
c : X → Y → 0        z : 1.
```

For a type A write `Kᵢ : A → 2` for the function constantly equal to tag
i. Give both trees the same simultaneous bindings

```text
a = f K_L,    b = f K_R,    d = g K_L,    e = g K_R.
```

Split on a, b, d, e in that order, on **every** path, leaving the unit
payloads unused. The first table returns L only on the row `L,R,L,R`.
It returns R on all fifteen other rows. The second table returns R on
all sixteen rows. It still contains the four splits. The different leaf
is a source of syntactic inequality. The lambda binders in the queries
have gone out of scope at this leaf.

Why is that row impossible? In a set model where f answers differently,
the constant functions on X must differ, so X must be inhabited.
Likewise Y must be inhabited. That contradicts c. One can even avoid
extracting points. To equate the two arguments of f, take a putative x.
Then `c x` shows that the two arguments of g coincide by extensionality.
The assumed different answers from g yield a contradiction, completing
the equality at x. See [`unreachable`](../formal/P15/Probes.lean).

The source context itself is consistent. Take X = Y = 0, the unique c,
and constant observers. Even if the four bindings and their branch
payloads are listed as additional *variables*, their types have values.
It is the demand that those values satisfy all four equations that fails.

### 3.1 Checking the printed focused rules

Here is a direct specification of the derivations in Figure 5. The same
construction works for every choice of the sixteen leaf tags.

```text
B       = ↑1 + ↑1
Arg(A)  = A → ↓B
Ask(A)  = ↑Arg(A) → ↓B
Δ       = f:Ask(X), g:Ask(Y), c:X → Y → ↓0, z:1
goal    = ∅ ; ↑Δ ⊢sinv t : ↓B | ∅.
```

The expressions `↑Δ` shift the four negative hypotheses individually.

1. **Root.** SINV-SAT yields the saturation judgment with old context
   empty, new context Δ and goal B. Choose the four calls above. Each
   call uses a new head, either f or g. They are four different negative
   neutrals of result ↓B. The selection is simultaneous. Its conclusion
   is the common let. The body premise has old context Δ, four pending
   positive hypotheses B and goal `∅ | B`.
2. **Arguments.** For each call use the negative variable and application
   rules. For its positive argument ↑Arg(A), use the rule embedding an
   invertible negative proof, then introduce `λx:A`. The old context is
   now Δ, with just x new. A is the positive atom X or the positive atom
   Y. SINV-SAT leads to an empty selection here. SAT with no bindings
   gives an invertible premise with empty pending context. SINV-SAT and
   SAT-UP now permit either injection, with the invertible proof of 1 as
   the shifted payload. Thus the four argument derivations are constant
   functions, including the same empty binding in each body.
3. **Body.** Use four invertible sum eliminations on each path. Each
   replaces a B by a fresh ↑1. The remaining pending hypotheses before
   the next phase are four shifts of units. SINV-SAT transfers them as
   four new negative unit variables. Choose no further bindings. As in
   step 2, the next empty phase permits the chosen literal tag. There
   are no references to any payload.
4. **Validity of one selector.** In all three kinds of saturation context
   the only eligible neutral result of the form ↓P is ↓B. This follows
   even before checking freshness. Induct on the negative spine. Its
   head has one of the displayed context types, an extra atom or an
   extra unit. None is a product. A projection would first need to
   derive a product, which no arrow here returns. Applications of
   f and g can only produce ↓B. The head c would have to consume
   positive atomic arguments of *both* types to produce ↓0. An argument
   of a positive atomic type in this phase must be a variable. No site
   contains both. A partial application to X still has arrow type.
   Unit hypotheses have no eliminations. This check allows *arbitrary*
   invertible terms at shifted argument types, even ones mentioning
   the new hypotheses. Such subderivations cannot add a variable to
   the surrounding scope. By Figure 6 the existing
   z : 1 retrieves ↑1, hence also B by injection. Figure 7 imposes no
   further choice at any of these sites.
5. **Total definition.** At Δ choose the intersection of the eligible
   set with the four displayed neutrals. At the argument and leaf sites
   choose the empty set. Distinguish these contexts by their head types
   and multiplicities, invariant under changes of bound names. At any
   other context, for each result type occurring in the eligible set
   choose one representative. Only finitely many result types occur,
   since elimination spines yield subformulas of context types. This
   defines one valid selector for both derivations. Eligibility is decided
   before applying it. At the root all four calls are eligible. This
   construction uses existence of a choice function for the other
   contexts. It makes no algorithmic claim about enumerating arbitrary
   sets of neutrals.

The requirement for a translation to retain neutral subterms, discussed
in the earlier [Scherer and Rémy draft](https://gallium.inria.fr/~scherer/research/unique_inhabitants/jfp.pdf),
is separate from Figure 7. All four query subterms of these actual trees
are selected at the root. Neither constant body contains a further call.
Theorem 13 as printed concerns saturated derivations, without a hypothesis
that a particular translation algorithm produced them.

### 3.2 Why adjacent invertible permutations do not identify the trees

This is an invariant of the common body block. Definition 10 permits
permutations of adjacent invertible rules in a phase. In Figure 5, SAT
introduces the common let before this invertible block. At the leaves
SINV-SAT changes the judgment, followed here by SAT, then SINV-SAT and
SAT-UP. The final choice of injection is a focused rule. An adjacent
invertible permutation cannot first cross any such change of phase. Between those boundaries the only invertible
operations here are matches on still pending binary sums. Unit payloads
are shifted hypotheses, with no invertible decomposition on the left.
Thus an exchange in this block transposes the middle two subtrees in

```text
test i (test j A B) (test j C D)
test j (test i A C) (test i B D).
```

This keeps the property “some body leaf emits L”. Closure under replacing
a subtree, symmetry and transitivity preserves it. No other invertible
rule can first appear in this block by such a permutation. The conclusion
is a positive goal, the only available pending formulas are B and ↑1,
and neither 0 nor a negative right connective occurs there. Changing
names or presentation order of the simultaneous bindings cannot affect
the existence of a left leaf. The calls themselves are outside the block.
In particular their occurrences of L do not count as left leaves.

The first tree has this property, the second does not. They are therefore
distinct on the printed reading of ≈icc.

### 3.3 Why ordinary βη already identifies the trees

This part is independent of any disputed result. Write `if p then s else t`
for case analysis with constant branches. Let `hit(a,b)` test for `L,R`.
Write `p = hit(a,b)` and `q = hit(d,e)`. The first table equals
`if p then q else R` and the second equals R. These are ground Boolean
identities lifted by substitution.

Under a fresh y : Y, an additional x : X gives `c x y : 0`. By empty η
the two constant functions supplied to f are equal, so `p = R` under y.
Function η and distribution of case through application now give

```text
(if p then K_L else K_R) = K_R                  at Y → 2.
```

Apply g to both sides and distribute the case to obtain
`(if p then d else e) = e`. Finally the Boolean identity

```text
(if p then hit(d,e) else R) = hit((if p then d else e), e)
```

reduces the first table to `hit(e,e) = R`. Each distribution follows by
strong sum η on an independent Boolean variable, checking its injections
and substituting the actual test. None of these η steps is assumed of
competitors in the maximum proof.

See [Guard](../formal/P15/Guard.lean) and
[`trees_equal`](../formal/P15/Probes.lean). Contextual equality then
follows by the easy direction E ⊆ C alone.

### 3.4 Consequence and scope

Before replacement all four calls are syntactically distinct. The
original batch satisfies the uniqueness test. At the different leaf,
Definition 12 sets both X and Y to 0. Now each observer's two arguments
are equal by empty η. In the focused replacement in section 6.3,
“Reduction to closed types”, the match at each lambda has zero branches.
Both constant bodies thus give the same absurd case. This happens
before the subsequent function elimination in Figure 9. Thus formerly distinct observations can
coalesce inside a simultaneous group. Figure 8 requires each new
neutral to be absent from the previous constraint environment Ξ. A
sequential listing of these duplicate observations would fail this
freshness check. For the actual simultaneous binding, testing against
the old Ξ alone need not detect duplicates *within* the batch. Definition
13 still requires the same name for identical neutral right-hand sides.
Keeping separate names with opposite answers is incompatible with that
validity condition. No ground substitution together with a closing
valuation realizes the row.

Taken together, sections 3.1–3.3 give a proposed counterexample to Theorem 13
as printed. Its force rests on the explicit comparison with the paper's
syntax and rules above. If a different restriction on saturation is
intended, it would need to exclude these derivations or equate their
trees while retaining completeness. The two ordinary terms are βη-equal.
Thus they give no counterexample to finite completeness.

## 4. Machine-checked boundary

- [Focused](../formal/P15/Focused.lean) checks the local judgments
  including the old/new split, eligibility of the selected heads, the
  shifted unit binders and all sixteen leaves. Unique head types identify
  f and g. The certificate omits unused binder names.
- [Labels](../formal/P15/Labels.lean) supplies four distinct result
  names, their order, the map from labelled swaps to anonymous swaps,
  a neutral-type bound, and a classical selector on abstract eligible
  pools. The pool already has its eligibility restriction. The theorem
  assumes the type of each member is derivable by the overestimate
  `Neutral`. It does not derive a full judgment for each expression in
  an arbitrary pool.
- [Exchange](../formal/P15/Exchange.lean) checks erasure on the exact
  ordered trees and an invariant even after forgetting the labels.
  [Probes](../formal/P15/Probes.lean) checks the ordinary βη derivation
  and contextual equivalence. [ProbeSearch](../formal/P15/ProbeSearch.lean)
  places both programs in a decidable class of tables that read each
  pair of constant probes once per path.

There is no formalization of the entire published calculus, of all
conversions on its terms, or of the full neutral-model transformation.
The passage from the printed rules to this fragment, including why no
other permutation can enter the block, remains a paper argument. The
Lean result establishes the local certificate. The full published
calculus has yet to be formalized.
