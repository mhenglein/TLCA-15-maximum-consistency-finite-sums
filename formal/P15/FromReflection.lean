import P15.ClosedTerms
import P15.Reindex
import P15.CodeModel

/-! The conditional argument needs just closed contextual reflection.
    This module imports neither the diagram construction nor its proof
    of reflection. -/
namespace P15
universe u v

/-- Equality under all interpretations in all bicartesian closed
    categories with the indicated object and hom universes. -/
def Categorical : Rel := fun {_ _} s t => ∀ C : BCCC.{u,v}, C.Valid s t

theorem BCCC.of_maximum (C : BCCC) (m : Maximum BetaEta) (h : ¬ C.Thin) : C.Valid = BetaEta := by
  funext Γ A s t
  apply propext
  exact ⟨fun e => m.2 C.Valid (C.candidate h) e, fun p V => C.sound V p⟩

theorem identification_of_maximum (m : Maximum BetaEta) : Categorical.{u,v} = BetaEta := by
  funext Γ A s t
  apply propext
  constructor
  · intro eq
    have e := eq BCCC.sets.{u,v}
    rw [BCCC.sets.of_maximum m BCCC.sets_nonThin] at e
    exact e
  · exact fun p C V => C.sound V p

/-- Scherer’s Corollary 6 implies both categorical maxima. We need
    only the inclusion from contextual equivalence at the empty context. -/
theorem simpson_of_closed_reflection
    (reflect : ∀ ⦃A⦄ ⦃s t : Tm [] A⦄, Contextual s t → BetaEta s t) :
    Maximum Categorical.{u,v} ∧ Closed.Maximum (Closed.restrict Categorical.{u,v}) := by
  have c := Closed.maximum_of_finite (fun _ _ _ e => reflect (finite_contextual e))
  have h := Local.maximum_of_closed c
  rw [identification_of_maximum h]
  exact ⟨h,c⟩

end P15
