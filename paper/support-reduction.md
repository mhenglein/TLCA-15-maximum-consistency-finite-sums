# Separating the two remaining questions

[The maximum proof](maximum.md) leaves joint reflection under ground
substitution. Here is a further reduction. It isolates one structural
rule about emptiness and one completeness question with a single varying
finite type. Lean proves the reduction. The two general statements remain
unproved.

## 1. Splitting on one atom

The proposed rule `AtomCase` is

```text
Γ,x:X   ⊢ s =βη t         Γ,n:X → 0 ⊢ s =βη t
------------------------------------------------
                Γ ⊢ s =βη t.
```

Both terms come from Γ, with no use of either new variable. This rule
does **not** give a term of `X + (X → 0)`. The support lemma for
contradictions alone cannot establish it for arbitrary equations.

Call a judgment *signed* if for every atom X in Γ or the result type A
there is a term in Γ of X or of X → 0. The signs must be justified by
terms. No such requirement is imposed on atoms used only in internal
annotations.

**First equivalence.** Maximum holds exactly if `AtomCase` holds and
joint reflection holds for signed judgments.

*Necessity.* In any finite model, inspect the list of values of X.
A nonempty list supplies the first assumption. An empty list and its
coverage proof supply the second. Either way, using the appropriate
equation proves semantic equality at the given environment. Finite
completeness then implies the proposed conclusion. Signed reflection
is a special case of general reflection.

*Sufficiency.* Start with finite equality. Split on each atom in the
interface, adding either the atom or its refutation to the context.
Finite equality survives weakening. Each branch records a sign and adds
no other atom. At the end the judgment is signed, and ground completeness
gives all its ground equations. Use signed reflection and remove the
splits in reverse order. [`maximum_iff_split`](../formal/P15/Split.lean)
checks both directions. The same file proves a restricted version
under the `InputsIn` and `OutputIn` hypotheses of the
[open fragment](constructive.md).

## 2. Equalizing the sizes of the nonempty atoms

**Transfer lemma.** Compare two ground assignments M and N. Suppose
for every atom in Γ or A there are maps

```text
e : ⟦MX⟧ → ⟦NX⟧       d : ⟦NX⟧ → ⟦MX⟧       d(e(x)) = x.
```

Agreement at N implies agreement at M. Equivalently, a disagreement
at M survives enlargement to N. This requires a logical relation at
functions. Arbitrarily extending a table of outputs does not explain
why terms with higher-order variables behave correctly.

*Proof.* Relate x and e(x) at each relevant atom. On atoms outside
the interface use any relation. Use the empty relation at 0, the total
one at 1, corresponding components at products, and identical tags
with related payloads at sums. At arrows relate functions taking related
arguments to related results. Induction on the term proves that related
environments yield related results. In particular, at a case expression
the two scrutinees take the same branch. At a lambda extend both
environments by any related pair. No atom occurring solely inside the
term needs an embedding.

For each interface type B lift e and d such that x is related to e(x)
and any y related to x satisfies d(y) = x. The first-order cases follow
componentwise. At an arrow B → C set

```text
e(f)(y) = e_C(f(d_B(y)))
d(g)(x) = d_C(g(e_B(x))).
```

For the first property, if x and y are related then d_B(y) = x.
For the second, apply related functions to x and e_B(x), then use the
recovery property at C. Thus any environment for M has a related
environment for N. Recovering both M results from one N result gives
equality. See [Transfer](../formal/P15/Transfer.lean).

**Common size theorem.** It suffices to test every inhabited ground
type K and all assignments of either 0 or K to atoms.

Fix a proposed M. Let K be a sum of all MX in the interface, with one
extra copy of 1. Repetitions are harmless. Use K for every atom whose
MX is inhabited, and 0 otherwise. An inhabited MX embeds into its own
summand and projects back using a chosen point on the other summands.
Take the first point of the finite list. When MX is empty both maps to
and from 0 are available by elimination. Apply the transfer lemma.
Soundness of the reverse inclusion is immediate by restriction.

[`uniform_maximum`](../formal/P15/Uniform.lean) therefore computes the
same greatest theory using these simpler tests. The common size is
chosen separately for each original model. This construction leaves the
size unbounded. It supplies no lower-bound theorem.

## 3. Fixing the support once

Fix a Boolean mark for each atom, justified on the interface by a term
of X for a positive mark or a term of X → 0 for a negative one. Such
marks exist for a signed judgment by induction over its finite list of
atom occurrences. For an inhabited ground K use the assignment

```text
M_K(X) = K if X is marked positive, and 0 otherwise.
```

In any assignment of 0 or K with a valuation of Γ the marks on the
interface are forced. A positive term cannot evaluate in 0, and a
negative one cannot refute a chosen point of K. Agreement on just
the interface suffices by the transfer lemma with identity maps
up to type transport. In the absence of a valuation agreement is
vacuous. Consequently on a signed judgment, testing precisely this
family as K varies is equivalent to all finite tests.

**Final reduction.** The theorem
[`maximum_iff_fixed`](../formal/P15/Fixed.lean) proves

```text
Maximum BetaEta  ↔  AtomCase ∧ FixedReflection.
```

`FixedReflection` asks for syntactic equality from agreement in that
one family, with the marks justified as above. This still allows
unrestricted higher-order variables and unbounded finite cardinalities.
It avoids a search for mutually compatible choices of which atoms are
empty inside a signed branch. Treating the individual branches separately
will only suffice if their equations can be recombined by `AtomCase`.

All the reductions in this note avoid classical choice. The proof using
arbitrary sets of eligible neutrals in the [audit](separation-audit.md)
is logically separate.
