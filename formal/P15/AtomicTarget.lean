import P15.SumRecovery
import P15.LongForms

/-! Extract the precise missing atomic conclusions. A tested atom
    already occurring as the result needs no rule since s supplies it. -/
namespace P15.Guarded
open Tm Support SyntaxRel
variable {Γ Δ : Cx} {A B : Ty} {i : Nat} {s t : Tm Γ A}

def Both (i : Nat) : Rel := fun {_ _} s t =>
  BetaEta (s.wk (B := .atom i)) t.wk ∧ BetaEta (s.wk (B := neg (.atom i))) t.wk

theorem Both.sub (h : Both i s t) (σ : Sub Γ Δ) : Both i (s.sub σ) (t.sub σ) := by
  have d (C : Ty) (p : BetaEta (s.wk (B := C)) t.wk) :
      BetaEta ((s.sub σ).wk (B := C)) (t.sub σ).wk := by
    rw [← wk_sub,← wk_sub]
    exact betaEta_sub p _
  exact ⟨d _ h.1,d _ h.2⟩

theorem Both.wk (h : Both i s t) : Both i (s.wk (B := B)) t.wk := by
  rw [← shift_eq,← shift_eq]
  exact h.sub _

theorem Both.apply (h : Both i s t) (f : Tm (A :: Γ) B) :
    Both i (f.fill s) (f.fill t) := by
  have d (C : Ty) (p : BetaEta (s.wk (B := C)) t.wk) :
      BetaEta ((f.fill s).wk (B := C)) (f.fill t).wk := by
    have q := change_input f p .shift
    change BetaEta (SyntaxRel.run f .shift s.wk) (SyntaxRel.run f .shift t.wk) at q
    rw [← shift_eq,← shift_eq]
    change BetaEta ((SyntaxRel.run f .ids s).sub .shift) ((SyntaxRel.run f .ids t).sub .shift)
    rw [run_sub,run_sub,shift_eq,shift_eq]
    exact q
  exact ⟨d _ h.1,d _ h.2⟩

def CaseAt (i : Nat) (A : Ty) :=
  ∀ ⦃Γ⦄ (s t : Tm Γ A), Both i s t → BetaEta s t

theorem CaseAt.prod (a : CaseAt i A) (b : CaseAt i B) : CaseAt i (.prod A B) := by
  intro Γ s t h
  have x := a s.fst t.fst (h.apply (fst (var .vz)))
  have y := b s.snd t.snd (h.apply (snd (var .vz)))
  exact (Conv.prodη rfl s).trans ((pairCongr x y).trans (Conv.prodη rfl t).symm)

theorem CaseAt.arr (A : Ty) (b : CaseAt i B) : CaseAt i (.arr A B) := by
  intro Γ s t h
  refine (Conv.arrη rfl s).trans (Conv.trans (lamCongr ?_) (Conv.arrη rfl _).symm)
  apply b
  exact (h.wk (B := A)).apply (app (var .vz) (var (.vs .vz)))

theorem CaseAt.sum (a : CaseAt i A) (b : CaseAt i B) : CaseAt i (.sum A B) := by
  intro Γ s t h
  have k : Both i (tag s) (tag t) := h.apply (tag (var .vz))
  apply recover_sum s t (boolean_atomCase _ _ i k.1 k.2)
  · apply a
    exact (h.wk (B := A)).apply (getL (var .vz) (var (.vs .vz)))
  · apply b
    exact (h.wk (B := B)).apply (getR (var .vz) (var (.vs .vz)))

/-- Follow products and sums and the codomain of every arrow.
    The domains are unrestricted. -/
def targets : Ty → List Nat
  | .atom j => [j]
  | .one | .zero => []
  | .prod A B | .sum A B => targets A ++ targets B
  | .arr _ B => targets B

theorem by_targets (h : ∀ j ∈ targets A, j ≠ i → CaseAt i (.atom j)) : CaseAt i A := by
  induction A with
  | atom j =>
    by_cases e : j = i
    · subst j
      intro Γ s t p
      exact SyntaxRel.drop s p.1
    · exact h j List.mem_cons_self e
  | zero => exact fun _ s t _ => .zeroη rfl s s t
  | one => exact fun _ s t _ => (Conv.oneη rfl s).trans (Conv.oneη rfl t).symm
  | prod _ _ a b =>
    exact (a (fun j d => h j (List.mem_append_left _ d))).prod
      (b (fun j d => h j (List.mem_append_right _ d)))
  | sum _ _ a b =>
    exact (a (fun j d => h j (List.mem_append_left _ d))).sum
      (b (fun j d => h j (List.mem_append_right _ d)))
  | arr A _ _ b => exact .arr A (b h)

theorem single_target (h : ∀ j ∈ targets A, j = i) : CaseAt i A :=
  by_targets (fun j d e => False.elim (e (h j d)))

def OtherAtom : Prop := ∀ i j, j ≠ i → CaseAt i (.atom j)

theorem atomCase_iff_other : AtomCase ↔ OtherAtom := by
  constructor
  · exact fun h i _ _ _ s t e => h s t i e.1 e.2
  · intro h Γ A s t i p n
    exact by_targets (fun j _ => h i j) s t ⟨p,n⟩

theorem maximum_iff_other : Maximum BetaEta ↔ OtherAtom ∧ LongForms.LongReflection := by
  rw [Transfer.maximum_iff_fixed,atomCase_iff_other,LongForms.fixed_iff_long]

end P15.Guarded
