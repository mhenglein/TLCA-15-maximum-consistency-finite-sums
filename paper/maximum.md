# Which maximum follows from separation?

*Local mathematical note, 13 December 2026. Results and limitations are
distinguished below. The Lean namespace is `P15`.*

**Result.** Agreement in all finite interpretations is the greatest
consistent typically ambiguous congruence containing β. It is also exactly
agreement under every ground substitution followed by syntactic βη.
Simpson’s proposed answer follows if ground substitutions jointly reflect
βη. The converse holds too. This note gives the reduction and explains
the remaining implication. [The constructive paper](constructive.md)
gives three restricted results and a bound on model size.

## 1. Precise statement

[Simpson’s Problem 15](https://tlca.di.unito.it/opltlca/opltlcasu22.html)
concerns simply typed terms with types

```text
A, B ::= X | 0 | 1 | A + B | A × B | A → B.
```

A **judgment** fixes a finite context Γ, a result type A and a term
Γ ⊢ s : A. All relations below compare terms at the same judgment.
Atoms have natural number names. A **ground** type has no atoms. Write
`2 = 1+1`, `L = inl ()`, `R = inr ()`.

A candidate T is an equivalence at each judgment, compatible with all term
constructors, including binding, and stable under adding unused variables.
It contains function, projection and sum β. It is preserved by *every*
simultaneous replacement of atoms by types, including types that still
contain atoms. This is typical ambiguity. T is consistent if it is not the
universal relation. The [Lean definitions](../formal/P15/Conversion.lean)
use an explicit weakening rule because variables are de Bruijn indices.
This is the ordinary structural reading of a typed congruence. A family
that can forget an equation on adding an unused variable would require
a different problem statement.

Closure under simultaneous term substitution follows. For
`Γ,x:B ⊢ s T t`, abstract x, substitute into the remaining Γ by induction,
apply both abstractions to the respective related arguments and use β.
For the empty context use weakening. This also allows renaming, exchange
and contraction. See [`Theory.replace`](../formal/P15/Congruence.lean).

Let E be strong βη. **Maximum** means E is a candidate and every candidate
T satisfies T ⊆ E. **Maximal** demands the inclusion only from those
candidates already satisfying E ⊆ T. Assuming η in T at the outset would
prove only the second statement.

## 2. Relating E to Simpson’s category formulation

Lean defines E syntactically using the strong equations in
[Scherer, Figure 2](https://arxiv.org/pdf/1610.01213v3#page=2).
Along with function and product η and uniqueness at 1, these include

```text
t[u/x] = case u of inl a ⇒ t[inl a/x] | inr b ⇒ t[inr b/x]
Γ ⊢ v : 0  implies  Γ ⊢ s = t : A.
```

Here x may occur zero, once or many times in t. The second law follows
from empty η by taking the body constant, and implies that η law in turn.
The first law gives equality by splitting on a free sum variable. This
yields the usual commuting equations by checking the two injections.
Reconstructing only the identity on a sum would leave a proof obligation.

For clarity, the categorical identification is a paper argument.

*Soundness.* In a bicartesian closed category, Γ × (−) is left adjoint to
(−) raised to Γ. Thus it preserves the initial object and binary coproducts.
The two branches out of Γ × (A+B) determine a map uniquely, proving the
first law. A term Γ → 0 gives a section Γ → Γ × 0 of the first projection.
The object Γ is then a retract of an initial object. Every two maps out of
Γ agree by precomposing with the projection and then the section. The
other laws are the product, terminal and exponential universal properties.

*Completeness.* Form the category of types with arrows A → B given by
one-variable terms `x:A ⊢ t:B` modulo E. Substitution respects E and is
associative with variables as identities. Products and 1 have their usual
terms and uniqueness by η. Initiality follows by empty elimination and
uniqueness at a context containing 0. The map from a binary sum is a
case with the two given arrows as branches. The β rules give its
restrictions and the displayed equation gives uniqueness. Abstraction
and application give the exponential adjunction, using product η to pack
and unpack the source. A context is represented by its iterated product,
ending in 1. Substituting projections for variables and a nested tuple
back for that product gives inverse operations modulo E. Induction on
terms now identifies interpretation at the generic atoms with the
original term class. An equation true in every bicartesian closed category
holds here, hence belongs to E. Lean checks the calculus and ordinary
set soundness, without a formal development of this category argument.

## 3. The bridge uses only β inside the candidate

**Lemma 1.** A candidate cannot identify the two closed tags.

Suppose `L T R`. Weaken into an arbitrary Γ. Plug into the scrutinee of

```text
case [·] of inl _ ⇒ s | inr _ ⇒ t.
```

Neither branch uses its new binder. The two sum β conversions give
`s T t` for any parallel terms. This contradicts consistency.
[`Theory.collapse`](../formal/P15/Bridge.lean) uses only congruence and β.
It also proves that distinguishing the two tags suffices for consistency.

**Lemma 2.** Every closed term of type 2 is β-convertible to a tag.

Use a logical predicate on terms in a fixed target context. At 0 it is
false. At an atom it requires β-conversion to a variable. At 1 it requires
β-conversion to (). At products require good projections. At sums require
β-conversion to an injection with good payload. At arrows require that
application to every good argument gives a good result. The predicate is
closed under β-conversion by induction on the type. Simultaneous
substitution of good terms gives a good result by induction on typing.
The lambda case extends the substitution with the argument and uses
function β. The case rule uses the specified tag, the extended substitution
in its selected branch and sum β. Empty elimination has an impossible
premise. Apply the result to the empty substitution. At 2, the payload
condition removes any remaining unit computation. See
[`boolCanonical`](../formal/P15/Canonicity.lean).

**Lemma 3.** Every candidate is included in C, Scherer’s contextual
equivalence from Definitions 3–4.

For every assignment M of ground types to atoms, take any one-hole
context K closing `MΓ ⊢ [·] : MA` at 2. The hole can be below lambdas
and case binders, including either branch. Apply typical ambiguity to
`s T t` and plug both results into K. Lemma 2 converts both closed answers
to tags. Distinct tags would violate Lemma 1. The answers are therefore
β-convertible. Only the final conversion of the two answers is required.
No η, permutation rule or confluence theorem is needed in T.

For example, let x and y have the same atomic type X. Substitute 2 for X.
The context `(λy. (λx. [·]) L) R` gives L from x and R from y. Without the
type substitution, the two arbitrary values of X needed here are missing.
See [`worked` and `variablesSeparated`](../formal/P15/Examples.lean).

The actual one-hole syntax is sufficient even if a formulation permits
more variables around a hole. Closing by a term substitution can be
implemented by abstraction and application. The next proof constructs
witnesses using exactly one occurrence of the hole.

## 4. The unconditional maximum

Let F compare every interpretation of `Ms` and `Mt` at every environment
of `MΓ`, for every ground M. Interpret 0 by the empty set, 1 by a
singleton and arrows by all functions. This is Scherer’s closed-type
version of finite equality. Every ground type denotes a finite set.
Conversely every finite cardinal is represented by a sum of copies of 1,
including 0. Bijections at atoms transport evaluations by induction on
terms, using conjugation for functions. For any given term pair only
finitely many atoms need representatives. This explains the link to the
usual finite-set formulation. The formal definition uses ground M.

**Lemma 4.** F = C.

From F, plugging preserves semantic equality. Apply Lemma 2 to both
answers and set soundness to rule out different tags. Auxiliary atoms
in a closing context can be interpreted by empty sets.

Conversely, a disagreement at a particular finite environment yields
a separating context. At each ground type build a finite list of all
values, a term writing each value, and a term reading a value to select
a prescribed continuation. Use empty elimination at 0, a single
continuation at 1, splitting at sums and successive projections at
products. To write a function, read the input and write the corresponding
output. To read a function, apply it to every represented input and
read the resulting finite vector. An empty domain gives an empty table.
The [table construction](../formal/P15/Enumeration.lean) needs no arbitrary
default in an empty codomain.

Close the parameters by lambda application to their written values.
Apply a test function to the resulting single hole. This function reads
its input, returning L on the first semantic value and R on every other
one. By soundness and Lemma 2 the two computations are β-convertible to
L and R respectively. This is an actual context returned by
[`separate`](../formal/P15/Separation.lean).

**Theorem.** F is a candidate and is maximum.

The equivalence and congruence rules for F follow from evaluation.
A type substitution followed by a ground assignment is a ground
assignment by composition, even when the substitution duplicates or
identifies atoms. F contains E by soundness and preserves the distinct
closed tags. Lemmas 3–4 give the upper bound. In particular, a candidate
need not already contain E for this bound to apply.
[`finite_maximum`](../formal/P15/Characterization.lean) has no reflection
hypothesis.

## 5. Why the last implication is exact

Since E ⊆ F and F is a candidate, maximality of E implies F ⊆ E.
The preceding theorem then gives maximum. The reverse implication is
immediate. This proves the equivalence of Simpson’s two questions in this
calculus, without treating the two definitions as interchangeable.

F uses semantic equality at every valuation. Define G by the syntactic
condition `Ms E Mt` for every ground M. Soundness gives G ⊆ F.
The reverse inclusion uses [`ground_complete`](../formal/P15/Ground.lean). Here is
the proof.

1. Call a type dense if equality after supplying every closed argument
   implies equality in that variable, with arbitrary parameters. The
   property holds for 0 by empty η and for 1 by unit η. It passes to sums
   by splitting, products by unpacking and retracts by precomposing with
   a retraction and substituting its section.
2. Every ground type belongs to the closure of 0 and 1 under those
   operations. For function spaces, recurse over the generation of the
   domain. Maps out of 0 reduce to 1, maps out of 1 to the codomain,
   maps out of a sum to a pair of maps, and maps out of a product to
   curried maps. A retraction in the domain induces one by precomposition.
   [The Lean proof](../formal/P15/Retractions.lean) needs only the indicated
   retractions.
3. Compare closed terms by induction on their ground result type. Use
   projections at products and β-canonicity plus injectivity of semantic
   injections at sums. For arrows abstract a fresh variable, use density
   in its type and apply the induction hypothesis at the codomain.
   Eliminate ground context variables one at a time by density. The
   interior of the terms can still contain arbitrary type annotations.

It follows that

```text
Maximum E  ↔  Maximal E  ↔  F ⊆ E  ↔  C ⊆ E  ↔  G ⊆ E.
```

The last step needed for a positive answer is therefore

```text
For all Γ ⊢ s,t : A,
    (for every ground M, MΓ ⊢ Ms =βη Mt : MA)
       implies Γ ⊢ s =βη t : A.
```

[`maximum_iff_joint`](../formal/P15/Ground.lean) checks necessity and
sufficiency. [`maximum`](../formal/P15/Maximum.lean) takes C ⊆ E as
an explicit input. That direction is stated in Scherer’s Corollary 6.
The argument above reproduces the needed elementary parts of the
separation approach. It does not use that corollary to prove itself.
The [proof audit](separation-audit.md) and [constructive results](constructive.md)
explain the remaining issue. The [support reduction](support-reduction.md)
splits it into two smaller statements.
