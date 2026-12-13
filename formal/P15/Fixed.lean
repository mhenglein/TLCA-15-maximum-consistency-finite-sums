import P15.Uniform

namespace P15.Transfer
open Support

abbrev Marks := Nat → Bool

def Marked (w : Marks) (Γ : Cx) (A : Ty) : Prop :=
  ∀ i ∈ Γ.flatMap names ++ names A,
    if w i then Nonempty (Tm Γ (.atom i)) else Nonempty (Tm Γ (neg (.atom i)))

def family (w : Marks) (K : Ty) : Assignment := fun i => if w i then K else .zero

theorem familyGround (w : Marks) {K : Ty} (k : K.ground) : GroundMap (family w K) := by
  intro i
  unfold family
  split
  · exact k
  · trivial

/-- The pattern of empty atoms is fixed. Only the common inhabited
    ground type varies, possibly with unbounded cardinality. -/
def FixedTests (w : Marks) : Rel := fun {_ _} s t =>
  ∀ K, K.ground → D K → Agree emptyAtoms (s.inst (family w K)) (t.inst (family w K))

def FixedReflection : Prop :=
  ∀ ⦃Γ A⦄ ⦃s t : Tm Γ A⦄ (w : Marks), Marked w Γ A → FixedTests w s t → BetaEta s t

variable {Γ : Cx} {A K : Ty} {M N : Assignment} {w : Marks}

theorem markable (h : SignedInterface Γ A) : ∃ w, Marked w Γ A := by
  have aux (xs : List Nat) (d : ∀ i ∈ xs, Knows Γ i) :
      ∃ w : Marks, ∀ i ∈ xs,
        if w i then Nonempty (Tm Γ (.atom i)) else Nonempty (Tm Γ (neg (.atom i))) := by
    induction xs with
    | nil => exact ⟨fun _ => false,by intro _ a; cases a⟩
    | cons i xs ih =>
      obtain ⟨u,b⟩ := ih (fun j e => d j (List.mem_cons_of_mem i e))
      have put (v : Bool)
          (p : if v then Nonempty (Tm Γ (.atom i)) else Nonempty (Tm Γ (neg (.atom i)))) :
          ∃ w : Marks, ∀ j ∈ i :: xs,
            if w j then Nonempty (Tm Γ (.atom j)) else Nonempty (Tm Γ (neg (.atom j))) := by
        refine ⟨fun j => if j = i then v else u j,?_⟩
        intro j e
        by_cases k : j = i
        · subst j; simpa using p
        · simp only [if_neg k]; exact b j ((List.mem_cons.mp e).resolve_left k)
      cases d i List.mem_cons_self with
      | inl a => exact put true a
      | inr a => exact put false a
  exact aux _ h

theorem forced (m : Marked w Γ A) (n : Allowed (fun _ => K) N) (v : D K)
    (g : Valuation (ctx N Γ)) (i : Nat) (e : i ∈ Γ.flatMap names ++ names A) :
    N i = family w K i := by
  have h := m i e
  unfold family
  by_cases b : w i = true <;> simp only [b, if_true] at h ⊢ <;> obtain ⟨t⟩ := h
  · rcases n i with k | k
    · exact k
    · have x : D (N i) := (t.inst N).eval g
      rw [k] at x
      exact Empty.elim x
  · rcases n i with k | k
    · have x : D (N i) → Empty := (t.inst N).eval g
      rw [k] at x
      exact Empty.elim (x v)
    · exact k

def agreeRel (M N : Assignment) : Relations M N :=
  fun _ x y => HEq x y

def agreeLift (i : Nat) (h : M i = N i) : Lift (agreeRel M N i) := by
  have aux (X Y : Ty) (e : X = Y) : Lift (fun (x : D X) (y : D Y) => HEq x y) := by
    subst Y
    exact ⟨id,id,fun _ => HEq.rfl,fun _ _ p => (eq_of_heq p).symm⟩
  exact aux _ _ h

theorem fixed_iff (h : Marked w Γ A) {s t : Tm Γ A} : FixedTests w s t ↔ FiniteEq s t := by
  constructor
  · intro p
    apply uniform_iff.mp
    intro K k v N n g
    exact transfer (agreeRel N (family w K)) s t
      (fun i e => agreeLift i (forced h n v g i e)) (p K k v) g
  · exact fun p K k _ => p _ (familyGround w k)

theorem maximum_iff_fixed : Maximum BetaEta ↔ AtomCase ∧ FixedReflection := by
  rw [maximum_iff_split]
  apply and_congr_right
  intro _
  constructor
  · intro last Γ A s t w h p
    have d : SignedInterface Γ A := by
      intro i e
      have q := h i e
      split at q
      · exact .inl q
      · exact .inr q
    exact last d (finite_iff_instances.mp ((fixed_iff h).mp p))
  · intro last Γ A s t d p
    obtain ⟨w,h⟩ := markable d
    exact last w h ((fixed_iff h).mpr (finite_iff_instances.mpr p))

end P15.Transfer
