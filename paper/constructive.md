# Constructive separation with empty types

This note gives two restricted positive answers. Each algorithm returns
a βη derivation or **syntax** for a type substitution and a closing context
that computes L and R by β. Neither algorithm uses Scherer’s contested
canonicity implication or classical choice.

They treat different restrictions. The first restricts the types of the
free variables and result but accepts arbitrary terms at those types.
The second restricts the form of the observations while admitting arbitrary
types in the background and in the arguments of those observations.

## 1. A support lemma for arbitrary contexts

The **support** of an interpretation is the set of atoms assigned a
nonempty type. Fix, for each atom X, any inhabited ground type K(X)
with a chosen value. For any finite Γ, one can construct either

- a term `Γ ⊢ q : 0`, or
- a ground substitution M with `M(X) ∈ {0, K(X)}` at every X, and
  a valuation of MΓ.

**Proof.** Take the finitely many atom occurrences in Γ. Branch on each
atom by adding either a variable of X or a variable of X → 0. Interpret
the first by K(X), the second by 0. Record in each branch both a term
and a semantic witness for a positive sign, or a refutation and a proof
of semantic emptiness for a negative sign. Repeated occurrences can be
handled by updating the sign and keeping the earlier hypotheses unused.

Propagate these signs through every type. A product is positive if both
factors are, a sum if either is. For A → B, a negative A gives the empty
eliminator after applying its refutation. A positive B gives a constant
function. Otherwise an inhabitant of A and a refutation of B refute the
arrow by application. These constructions work simultaneously for
ordinary terms and the semantic values after substitution.

At a leaf a negative entry of Γ contradicts its original variable.
If all entries are positive, return the values. If both branches of
a split at X give contradictions, abstract the first to `n : X → 0`
and the second to `m : (X → 0) → 0`. The application `m n` refutes
the unsplit context. There is no use of excluded middle *inside* the
object calculus. A successful valuation immediately leaves the search.

If Γ proves X then any successful M gives X its K(X) value space,
since otherwise evaluation of that proof inhabits the empty set.
One can choose K(X) large enough for every named variable. This last
fact preserves room for distinct names. It does not force an arbitrary
set of function equations to have a simultaneous solution.

[Lean implementation](../formal/P15/Support.lean) ·
[Why zero matters](separation-audit.md)

## 2. A finite search for open terms

Choose a finite list U of atom names allowed to be empty. Enumerate all
maps sending these atoms independently to 0 or 2 and all others to 2.
The notation G denotes any ground type. Let N stand for a refutation
`A₁ → … → Aₖ → 0`, including k = 0, with unrestricted argument types.
Let N[U] require every atom in it to lie in U. The following grammar
states the bounds on the interface.

```text
input I   ::= X | 0 | 1 | I × I | I + I | G → I | N[U]
output O  ::= X | 0 | 1 | O × O | O + O | I → O | N
```

For every context of inputs and any output, two terms are βη-equal
if and only if all the enumerated interpretations agree at all
environments. There is no bound on internal annotations. Thus assigning
each atom two values suffices when U is empty and the grammar applies.
With U containing the atoms in the judgment the result permits arbitrary
negated assumptions.

**Step 1. Reduce the contexts.** Call a base context one whose variables
have atomic or N[U] types. Say Γ is tested if all substitutions into base
contexts together reflect arbitrary βη equations over Γ. Every base
context is tested by the identity. Adding a base variable preserves this
property by abstraction, extending substitutions and applying a resulting
function equality to the fresh variable. Products in the context are
unpacked. Sums are split by strong η. Density handles 0 and 1.
Being tested descends along retractions of inputs. The four retractions
for [ground domains](maximum.md) turn arrows `G → I` into cases already
handled. This proves the context claim by induction on I.

**Step 2. Check base contexts.** Apply the support lemma with K(X) = 2.
If the base context proves 0, all its equations follow. Otherwise it
has a valuation in the list of tests. Indeed, match the found model
on U and use 2 everywhere else. All refutation types stay the same.
Every atomic variable necessarily had an inhabited type. In this model
distinct variables of the same atom can be distinguished by changing
their two assigned bits independently. Keeping the other entries of
the environment fixed is legal because types are nondependent.

In a consistent base context every variable satisfies the logical
predicate of [Lemma 2](maximum.md). For an atom this uses the variable
itself. A refutation variable satisfies the arrow clauses since a full
application could only result in an impossible term of 0. It follows that
every term at an atom is β-convertible to a variable and every sum term
is β-convertible to an injection with a good payload.

**Step 3. Induct on the output.** For atoms reduce to a base context,
then apply Step 2 to the two variables. For sums the existence of one
valuation forces the same tag. In every valuation the two payloads
then agree. Apply the induction hypothesis. Use projections at products.
For an arrow `I → O`, extend by I, apply both sides to the variable and
use η. At any negative result apply the two sides to fresh variables
until they have type 0, then use empty η and abstract back. This proves
the difficult direction. Soundness gives the converse.

The finite enumeration of environments and the reader from
[the maximum proof](maximum.md) turn a disagreement into a closing
context. The empty list of environments is handled as universal
agreement. For example the assumptions `¬¬X, ¬Y` and the two literal
answers force the search to choose `X = 2` and `Y = 0`.

**Limit.** For `f : X → X, x : X` the two terms `f³ x` and `f x`
agree whenever X has at most two elements. Among `x, f x, f² x`
some two coincide. Each of the three possible coincidences proves the
claim. At a three-cycle they differ, and [Boundary](../formal/P15/Boundary.lean)
constructs a separator. The unrestricted endomorphism input lies outside
the grammar.

[Context reduction](../formal/P15/Points.lean) ·
[Model enumeration](../formal/P15/Masks.lean) ·
[`supports_complete`](../formal/P15/TwoPoint.lean) ·
[`compareSupports`](../formal/P15/Algorithm.lean)

## 3. Paired tests of higher-order variables

Fix any background context Γ and any finite sequence of types Aᵢ.
Extend Γ by fresh independent variables

```text
fᵢ : (Aᵢ → 2) → 2.
```

At level i ask fᵢ about `K_L = λx:Aᵢ. L` and `K_R = λx:Aᵢ. R`.
Branch on both answers. Each path performs each pair once in the same
order. At a leaf emit a literal L or R. Leaves never inspect Γ.
A table is the assignment of these literals to all rows.

**Criterion.** Given a row r, form Pᵣ by taking a product of the Aᵢ for
which the two answers *of that observer* differ, starting at 1.
Two tables are βη-equal precisely when their literals agree on every
row for which `Γ, p:Pᵣ` does not prove 0.

### A reachable difference gives a separator

A consistent extended context gives a valuation by the support lemma
with K(X) = 1. For an equal pair of answers, assign the observer the
constant returning that answer. For a mixed pair take the indicated
point x of Aᵢ from the product. Assign `λk. k x` for L,R or its Boolean
negation for R,L. These choices are independent because each observer
is fresh. They realize the row and distinguish the tables when the
literals differ. Reversing a final Boolean test if necessary gives the
requested L,R orientation. In Lean the general finite reader already
chooses this orientation.

Conversely a mixed pair cannot be realized when its domain is empty,
since the two constant functions would coincide. In these finite models
one may inspect the list of domain values to get a point whenever the
answers differ. Thus any realized row gives the required support.
This semantic observation alone does not prove βη equality on all
other branches.

### How to discard an impossible difference syntactically

At a node set `a = f K_L` and `b = f K_R`. Denote the corresponding
four-way case by `Q(a,b,l,u,w,r)` in LL, LR, RL, RR order.
Suppose the diagonal children already agree. For the two mixed
children suppose only

```text
Γ′,x:A ⊢ u = v : 2       Γ′,x:A ⊢ w = z : 2,
```

where the terms on each side are weakened from Γ′. The required
equation in Γ′ is

```text
Q(a,b,l,u,w,r) = Q(a,b,l,v,z,r).
```

Let p be the Boolean test that u and v agree **and** w and z agree.
In Γ′,x:A it equals L. By function η, applying to that x and moving
a case through application,

```text
(if p then K_L else K_R) = K_L                    at A → 2.
```

Apply f and commute case through its argument. This gives
`(if p then a else b) = a`. Replace a on both sides by this conditional.
The desired identity is now a ground Boolean calculation followed by
substitution. When p is L the respective mixed children agree. When
p is R both tests use b and neither mixed child is reached. This is
[`mixed`](../formal/P15/Gates.lean). It uses no assumption that A
has a point in Γ′.

### Recursion and exact scope

The solver carries a type P of witnesses already required. Its positive
answer is stable under any substitution into a context that supplies P.
At a leaf, identical literals require no test. Different literals invoke
the support lemma on `Γ,p:P`. A contradiction gives equality by empty η,
while a valuation gives a witness. At a node recurse with P for LL
and RR and with P × A for LR and RL. The preceding argument combines
four successes. A failure propagates the appropriate observer assignment
up one level. At the root use P = 1. This proves the criterion, and
the candidate inclusion follows from Boolean collapse.

[`compareTables` and `table_maximum`](../formal/P15/ProbeSearch.lean)
check the algorithm and its two possible outcomes. The explicit
row-by-row criterion above is a mathematical description of the
recursion. The Lean return type carries the equality proof or
separator directly.

The [four-test example](separation-audit.md) has X,Y as the two
domains. Only the row L,R,L,R differs. Its witness would have to
supply X and Y together, contradicting `c : X → Y → 0`. The checked
algorithm returns equality. Removing c yields a separator. These
are executable [regression checks](../formal/Smoke.lean).

The construction handles higher-order Aᵢ and arbitrary Γ, but the calls
are to constant predicates. With general arguments, distinct replies
require a point where *those arguments* disagree. The point may depend
on other calls, including calls to the same variable. The product P
alone no longer records the required conditions.
