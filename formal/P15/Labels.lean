import P15.Exchange

/-!
Names for the simultaneous let results. Only the invertible phase
between this let and a tag is considered. Each path consumes the
same four distinct names. Unit payloads are unused.
-/
namespace P15.Focused
open Probes F

inductive Axis where
  | a | b | c | d
  deriving DecidableEq

def Axis.test : Axis → Expr
  | .a => query true true
  | .b => query true false
  | .c => query false true
  | .d => query false false

def order : List Axis := [.a,.b,.c,.d]
theorem heads : order.Nodup ∧ order.map Axis.test = queries := ⟨by decide,rfl⟩

inductive Tree where
  | leaf (b : Bool)
  | test (i : Axis) (l r : Tree)

def Tree.forget : Tree → Expr
  | .leaf b => .bind [] (lit b)
  | .test _ l r => .branch l.forget r.forget

inductive Ordered : List Axis → Tree → Prop where
  | leaf : Ordered [] (.leaf b)
  | test : Ordered is l → Ordered is r → Ordered (i :: is) (.test i l r)

def named (s : Table4) : Tree :=
  let fourth i j k := Tree.test .d (.leaf (s i j k true)) (.leaf (s i j k false))
  let third i j := Tree.test .c (fourth i j true) (fourth i j false)
  let second i := Tree.test .b (third i true) (third i false)
  .test .a (second true) (second false)

theorem ordered (s : Table4) : Ordered order (named s) ∧ (named s).forget = body s := by
  refine ⟨?_,rfl⟩
  unfold order named
  dsimp only
  apply Ordered.test <;> apply Ordered.test <;> apply Ordered.test <;> apply Ordered.test <;>
    apply Ordered.leaf

/-- Adjacent invertible match permutations in this block. -/
inductive Permute : Tree → Tree → Prop where
  | refl (t) : Permute t t
  | symm : Permute s t → Permute t s
  | trans : Permute s t → Permute t u → Permute s u
  | congr : Permute l x → Permute r y → Permute (.test i l r) (.test i x y)
  | turn : i ≠ j →
      Permute (.test i (.test j a b) (.test j c d)) (.test j (.test i a c) (.test i b d))

theorem Permute.forget {s t} (h : Permute s t) : Exchange s.forget t.forget := by
  induction h with
  | refl => exact .refl _
  | symm _ k => exact .symm k
  | trans _ _ k p => exact .trans k p
  | congr _ _ k p => exact .branches k p
  | turn => exact .swap

theorem named_distinct : ¬ Permute (named special) (named blank) :=
  fun p => distinct_bodies p.forget

/-- Index-level neutral rules, forgetting the arguments of shifts
    entirely. Every invertible derivation is allowed there. -/
inductive NeutralArg (Γ : List F) : F → Prop where
  | var : atom i ∈ Γ → NeutralArg Γ (atom i)
  | suspend (N : F) : NeutralArg Γ (up N)
  | inl : NeutralArg Γ P → NeutralArg Γ (sum P Q)
  | inr : NeutralArg Γ Q → NeutralArg Γ (sum P Q)

inductive Neutral (Γ : List F) : F → Prop where
  | var : n ∈ Γ → Neutral Γ n
  | call : Neutral Γ (arr p n) → NeutralArg Γ p → Neutral Γ n
  | fst : Neutral Γ (prod n m) → Neutral Γ n
  | snd : Neutral Γ (prod n m) → Neutral Γ m

theorem NeutralArg.available_arg {Γ p} (h : NeutralArg Γ p) : available Γ p := by
  cases h with
  | var k => exact k
  | suspend | inl | inr => trivial

theorem Neutral.spine {Γ n} (p : Neutral Γ n) : Spine Γ n := by
  induction p with
  | var h => exact .hyp h
  | call _ a i => exact .app i a.available_arg
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i

/-- S and the chosen subset are predicates on a neutral and its result.
    The selector is extended by an arbitrary covering selection elsewhere.
    No enumeration of an infinite set of terms is postulated. -/
abbrev Pool := Expr → F → Prop
def FinitePool (T : Pool) := ∃ xs : List (Expr × F), ∀ n p, T n p → (n,p) ∈ xs
def Covers (S T : Pool) := FinitePool T ∧ (∀ n p, T n p → S n p) ∧
    ∀ n p, S n p → ∃ m, T m p
def ValidAt (Γ : List F) (S T : Pool) := FinitePool T ∧ (∀ n p, T n p → S n p) ∧
    ∀ n p, S n p → Strong Γ p ∨ ∃ m, T m p

def chooseHere (Γ : List F) (S : Pool) : Pool := fun n p =>
  S n p ∧ n ∈ preferred Γ ∧ p = Bit

theorem choose_ok {Γ : List F} {S : Pool} (s : Safe Γ) (h : ∀ n p, S n p → Neutral Γ (down p)) :
    ValidAt Γ S (chooseHere Γ S) := by
  refine ⟨⟨(preferred Γ).map (fun n => (n,Bit)), ?_⟩,fun _ _ k => k.1, ?_⟩
  · intro n p k
    exact List.mem_map.mpr ⟨n,k.2.1,by rw [k.2.2]⟩
  · exact fun n p k => .inl (valid s p (h n p k).spine)

def selector (f : List F → Pool → Pool) (Γ : List F) (S : Pool) : Pool :=
  fun n p => (Safe Γ ∧ chooseHere Γ S n p) ∨ (¬ Safe Γ ∧ f Γ S n p)

theorem restricted {Γ : List F} {S : Pool} (f : List F → Pool → Pool)
    (s : Safe Γ) (h : ∀ n ∈ preferred Γ, S n Bit) (n : Expr) (p : F) :
    selector f Γ S n p ↔ n ∈ preferred Γ ∧ p = Bit := by
  constructor
  · rintro (⟨_,_,k⟩ | ⟨k,_⟩)
    · exact k
    · exact False.elim (k s)
  · rintro ⟨k,rfl⟩
    exact .inl ⟨s,h n k,k,rfl⟩

theorem selector_valid {Γ : List F} {S : Pool} (f : List F → Pool → Pool)
    (h : ∀ n p, S n p → Neutral Γ (down p)) (outside : ¬ Safe Γ → Covers S (f Γ S)) :
    ValidAt Γ S (selector f Γ S) := by
  have d : Decidable (Safe Γ) := by unfold Safe; infer_instance
  cases d with
  | isTrue s =>
    have e : selector f Γ S = chooseHere Γ S := by
      funext n p; simp [selector,s]
    rw [e]
    exact choose_ok s h
  | isFalse s =>
    have e : selector f Γ S = f Γ S := by
      funext n p; simp [selector,s]
    rw [e]
    obtain ⟨k,l,r⟩ := outside s
    exact ⟨k,l,fun n p t => .inr (r n p t)⟩

/-- Possible heads and their neutral elimination results. -/
def results : F → List F
  | arr p n => arr p n :: results n
  | prod n m => prod n m :: (results n ++ results m)
  | n => [n]

theorem inResults (n : F) : n ∈ results n := by
  cases n <;> simp [results]

theorem results_nested {n m : F} (h : n ∈ results m) (p : F) (l : p ∈ results n) :
    p ∈ results m := by
  induction m with
  | arr _ _ _ ih =>
    rw [results] at h ⊢
    rcases List.mem_cons.mp h with rfl | k
    · exact l
    · exact List.mem_cons_of_mem _ (ih k)
  | prod _ _ a b =>
    rw [results] at h ⊢
    rcases List.mem_cons.mp h with rfl | k
    · exact l
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr ((List.mem_append.mp k).imp a b))
  | atom | zero | one | sum | up | down =>
    simp only [results,List.mem_singleton] at h
    subst n; exact l

theorem Neutral.reachable {Γ n} (h : Neutral Γ n) : n ∈ Γ.flatMap results := by
  induction h with
  | var a => exact List.mem_flatMap.mpr ⟨_,a,inResults _⟩
  | call _ _ i | fst _ i | snd _ i =>
    obtain ⟨m,a,b⟩ := List.mem_flatMap.mp i
    refine List.mem_flatMap.mpr ⟨m,a,results_nested b _ ?_⟩
    simp [results, inResults]

/-- A single valid function for every eligible pool, realizing exactly
    the specified choices at all local sites. Choosing a representative
    of an arbitrary nonempty predicate here is classical. -/
theorem exists_selector :
    ∃ g : List F → Pool → Pool,
      (∀ Γ S, (∀ n p, S n p → Neutral Γ (down p)) → ValidAt Γ S (g Γ S)) ∧
      (∀ Γ S, Safe Γ → (∀ n ∈ preferred Γ, S n Bit) →
        ∀ n p, g Γ S n p ↔ n ∈ preferred Γ ∧ p = Bit) := by
  classical
  let pick := fun (S : Pool) p =>
    if e : ∃ n, S n p then Classical.choose e else Expr.unit
  let f := fun (_ : List F) (S : Pool) (n : Expr) p => S n p ∧ n = pick S p
  refine ⟨selector f, ?_, fun _ _ s h => restricted f s h⟩
  intro Γ S h
  apply selector_valid f h
  intro _
  let remove : F → F := fun p => match p with | down q => q | t => t
  refine ⟨⟨(Γ.flatMap results).map (fun q => (pick S (remove q),remove q)), ?_⟩,
    fun _ _ k => k.1, ?_⟩
  · intro n p k
    exact List.mem_map.mpr ⟨down p,(h n p k.1).reachable,by rw [k.2]⟩
  · intro n p k
    have e : ∃ n, S n p := ⟨n,k⟩
    exact ⟨pick S p, by simpa only [pick,dif_pos e] using Classical.choose_spec e, rfl⟩

/-- In the chosen leaf context, the count in Definition 12 is zero
    for each atom. Keeping the four matched sums adds no atomic name. -/
theorem leaf_count (i : Bool) :
    (base ++ units).count (atom i) = 0 ∧
    (base ++ [Bit,Bit,Bit,Bit] ++ units).count (atom i) = 0 := by
  cases i <;> decide

/-- Both tests of a single observer coincide after the empty assignment.
    This statement is about ordinary terms, independently of focusing. -/
theorem merged {Γ : Cx} (f : Tm Γ (Observer .zero)) : BetaEta (oneTest f) (otherTest f) :=
  (theory true).applyBoth (.refl f) (lamCongr (.zeroη rfl (.var .vz) yes no))

end P15.Focused
