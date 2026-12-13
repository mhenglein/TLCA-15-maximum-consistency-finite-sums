import P15.TwoPoint

/-!
The reflection question separates into an equational rule for removing
a support split, and reflection in contexts with explicit signs.
-/
namespace P15
open Tm Support

def Knows (Γ : Cx) (i : Nat) : Prop :=
  Nonempty (Tm Γ (.atom i)) ∨ Nonempty (Tm Γ (neg (.atom i)))

def SignedInterface (Γ : Cx) (A : Ty) : Prop :=
  ∀ i ∈ (Γ.flatMap names ++ names A), Knows Γ i

def SignedReflection : Prop :=
  ∀ ⦃Γ A⦄ ⦃s t : Tm Γ A⦄, SignedInterface Γ A → GroundInstances s t → BetaEta s t

def AtomCase : Prop :=
  ∀ ⦃Γ A⦄ (s t : Tm Γ A) (i : Nat),
    BetaEta (s.wk (B := .atom i)) t.wk →
    BetaEta (s.wk (B := neg (.atom i))) t.wk → BetaEta s t

variable {Γ Δ : Cx} {A B : Ty}

def Listing.pointOrEmpty {α : Type} (l : Listing α) : Sum α (α → Empty) :=
  match h : l.elems with
  | [] => .inr (fun x => False.elim (by have a := l.covers x; rw [h] at a; cases a))
  | x :: _ => .inl x

theorem finite_cases {s t : Tm Γ A} (i : Nat)
    (p : FiniteEq (s.wk (B := .atom i)) t.wk)
    (n : FiniteEq (s.wk (B := neg (.atom i))) t.wk) : FiniteEq s t := by
  intro M m g
  have lift (B : Ty) (h : FiniteEq (s.wk (B := B)) t.wk) (x : D (B.inst M)) :
      (s.inst M).eval g = (t.inst M).eval g := by
    have k := h M m (g.push (A := B.inst M) x)
    rw [inst_wk, inst_wk, eval_wk, eval_wk] at k
    exact k
  cases (present (M i) (m i)).values.pointOrEmpty with
  | inl v => exact lift (.atom i) p v
  | inr z => exact lift (neg (.atom i)) n z

theorem signed_cases {U : List Nat} (h : InputsIn U Γ) (a : OutputIn U A)
    (s t : Tm Γ A) (i : Nat)
    (p : BetaEta (s.wk (B := .atom i)) t.wk)
    (n : BetaEta (s.wk (B := neg (.atom i))) t.wk) : BetaEta s t :=
  candidate_supports finite_candidate h a (finite_cases i (eta_finite p) (eta_finite n))

theorem Knows.weaken {i} (h : Knows Γ i) : Knows (B :: Γ) i := by
  unfold Knows at h
  rcases h with ⟨⟨t⟩⟩ | ⟨⟨n⟩⟩
  · exact .inl ⟨t.wk⟩
  · exact .inr ⟨n.wk⟩

theorem split_many
    (cut : ∀ ⦃Δ⦄ (a b : Tm Δ A) (i : Nat),
      BetaEta (a.wk (B := .atom i)) b.wk →
      BetaEta (a.wk (B := neg (.atom i))) b.wk → BetaEta a b)
    (last : SignedReflection) (xs : List Nat)
    (s t : Tm Γ A) (h : FiniteEq s t)
    (left : ∀ i ∈ Γ.flatMap names ++ names A, i ∈ xs ∨ Knows Γ i) : BetaEta s t := by
  induction xs generalizing Γ with
  | nil =>
    apply last _ (finite_iff_instances.mp h)
    intro i e
    exact (left i e).resolve_left (by simp)
  | cons i xs ih =>
    apply cut s t i
    · apply ih _ _ (finite_candidate.wk h)
      intro j e
      by_cases q : j = i
      · subst j; exact .inr (.inl ⟨var .vz⟩)
      · have k : j ∈ Γ.flatMap names ++ names A := by
          simpa [names,q] using e
        rcases left j k with u | v
        · exact .inl ((List.mem_cons.mp u).resolve_left q)
        · exact .inr v.weaken
    · apply ih _ _ (finite_candidate.wk h)
      intro j e
      by_cases q : j = i
      · subst j; exact .inr (.inr ⟨var .vz⟩)
      · have k : j ∈ Γ.flatMap names ++ names A := by
          simpa [names,neg,q] using e
        rcases left j k with u | v
        · exact .inl ((List.mem_cons.mp u).resolve_left q)
        · exact .inr v.weaken

theorem maximum_iff_split : Maximum BetaEta ↔ AtomCase ∧ SignedReflection := by
  rw [maximum_iff_finite]
  constructor
  · intro k
    exact ⟨fun _ _ _ _ i p n => k (finite_cases i (eta_finite p) (eta_finite n)),
      fun _ _ _ _ _ g => k (finite_iff_instances.mpr g)⟩
  · rintro ⟨cut,last⟩ Γ A s t h
    exact split_many (fun _ a b => cut a b) last (Γ.flatMap names ++ names A) s t h (fun _ e => .inl e)

end P15
