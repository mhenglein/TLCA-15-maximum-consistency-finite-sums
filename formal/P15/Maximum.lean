import P15.Semantics
import P15.Canonicity

namespace P15

/-- The one direction of Scherer's Corollary 6 needed here. -/
def Reflection : Prop := Included Contextual BetaEta

theorem maximum (reflection : Reflection) : Maximum BetaEta :=
  maximum_of_contextual dropBinder boolCanonical (candidate true) reflection

theorem maximal (reflection : Reflection) : Maximal BetaEta :=
  (maximum reflection).maximal

theorem proper_extension_collapses (reflection : Reflection)
    {R : Rel} (h : Theory R) (amb : Ambiguous R)
    {Γ A} {s t : Tm Γ A} (eq : R s t) (extra : ¬ BetaEta s t) : Total R := by
  by_cases total : Total R
  · exact total
  · exact False.elim (extra ((maximum reflection).2 R ⟨h, amb, total⟩ eq))

end P15
