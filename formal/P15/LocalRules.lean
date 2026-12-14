import P15.ClosedMaximum

/-! Check two readings of a congruence on open terms. Local
    compatibility alone never adds a new variable to the context.
    In that setting, consistency on closed terms matters. -/
namespace P15.Local
open Tm
universe u v

variable {R : Rel} {Γ Δ : Cx} {A B : Ty} {s t : Tm Γ A}

/-- Abstract all the free variables on the competitor side. Reflect
    abstraction only in the target theory. -/
theorem upper (h : Rules R) (m : Closed.Step (Closed.restrict R))
    (d : ¬ R (yes (Γ := [])) no) (e : R s t) : BetaEta s t := by
  exact abstract_all h (fun _ _ _ p => Closed.upper (onClosed h) m d p) e

/-- Nontriviality at a single closed type suffices even without
    weakening or term substitution in the competing family. -/
def Admissible (R : Rel) : Prop :=
  Rules R ∧ Ambiguous R ∧ Closed.Consistent (Closed.restrict R)

theorem maximum : Admissible Categorical.{u,v} ∧
    ∀ R : Rel, Admissible R → Included R Categorical.{u,v} := by
  refine ⟨⟨of_theory simpson.1.toTheory,simpson.1.types,Closed.member.consistent⟩,?_⟩
  rintro R ⟨h,a,d⟩ Γ A s t e
  rw [identification]
  exact upper h (Closed.of_typical (fun M _ _ _ p => a M p))
    ((Closed.consistent_iff (onClosed h)).mp d) e

/-- Structural congruences also need only the single-atom tests
    on closed equations. In particular, finite substitutions suffice. -/
theorem single_atom (h : Theory R) (m : Closed.Step (Closed.restrict R))
    (d : Consistent R) : Included R Categorical.{u,v} := by
  rw [identification]
  exact fun _ _ _ _ e => upper (of_theory h) m (fun p => d (h.collapse dropBinder p)) e

theorem hole_length (c : Hole Γ A Δ B) : Δ.length ≤ Γ.length := by
  induction c <;> first
    | assumption
    | exact Nat.le_refl _
    | (simp only [List.length_cons] at *; omega)

/-- Equate everything at the empty context, and only βη elsewhere. -/
def exampleRel : Rel := fun {Γ _} s t => Γ = [] ∨ BetaEta s t

theorem example_rules : Rules exampleRel where
  contains := fun _ _ _ _ p => .inr (beta_subset true p)
  symm := fun _ _ _ _ p => p.imp_right Conv.symm
  trans := by
    rintro Γ A s t u (e|p) (f|q)
    · exact .inl e
    · exact .inl e
    · exact .inl f
    · exact .inr (p.trans q)
  plug := by
    rintro Γ A Δ B c s t (e|p)
    · have l := hole_length c
      rw [e] at l
      exact .inl (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l))
    · exact .inr (.plug c p)

theorem example_types : Ambiguous exampleRel := by
  rintro M Γ A s t (e|p)
  · subst Γ; exact .inl rfl
  · exact .inr (ambiguous true M p)

theorem example_open : ¬ exampleRel (yes (Γ := [.one])) no := by
  rintro (p|e)
  · cases p
  · have b : (Sum.inl () : Sum Unit Unit) = Sum.inr () :=
      sound (V := emptyAtoms) e (Env.push .nil ())
    cases b

theorem example_consistent : Consistent exampleRel :=
  fun h => example_open (h _ _)

/-- A counterexample only to dropping weakening *and* treating
    non-totality anywhere, even only at an open judgement, as consistency. -/
theorem boundary : Rules exampleRel ∧ Ambiguous exampleRel ∧ Consistent exampleRel ∧
    ¬ Theory exampleRel ∧ Included Categorical.{u,v} exampleRel ∧
    ¬ Included exampleRel Categorical.{u,v} := by
  have q : exampleRel (yes (Γ := [])) no := .inl rfl
  refine ⟨example_rules,example_types,example_consistent,?_,?_,?_⟩
  · exact fun h => example_open (h.wk q)
  · rw [identification]
    exact fun _ _ _ _ p => .inr p
  · rw [identification]
    exact fun h => different true (h q)

end P15.Local
