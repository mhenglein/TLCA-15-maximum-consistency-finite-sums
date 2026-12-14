import P15.Witness
import P15.ClosedTerms

/-! Prove the closed maximum first. Binding the free variables of an
    open equation reduces the structural maximum to this very result. -/
namespace P15

theorem Closed.syntactic : Closed.Maximum (Closed.restrict BetaEta) :=
  Closed.maximum_of_finite (fun _ _ _ e => Witness.finite e)

theorem Diagrams.fullMaximum : Maximum BetaEta := Local.maximum_of_closed Closed.syntactic

end P15

/-! Traces remain available as a separate corollary of the comparison. -/
namespace P15.Diagrams
open SyntaxRel LongForms Tm
variable {Γ : Cx} {n : Nat}

theorem realize {p : Tm Γ two} (cΓ : ∀ ⦃A⦄, Var Γ A → Simple A)
    (i : Ranked n false p) (b : Diagram n (namesOf Γ))
    (h : i.read (assignNames Γ) b = true) : Samples.accepts p := by
  obtain ⟨M,m,w⟩ := realize_rank cΓ .tag n
  obtain ⟨v,t⟩ := w b
  apply Samples.trace_of_model i.form m v
  cases eq : (p.inst M).eval v with
  | inl => rfl
  | inr =>
    have r : i.read (assignNames Γ) b = false :=
      t i .no eq
    rw [h] at r
    cases r

theorem realize_top {p : Tm Γ two} (cΓ : ∀ ⦃A⦄, Var Γ A → Simple A)
    (i : Ranked (n+1) false p) (b : Diagram (n+1) (namesOf Γ))
    (h : i.read (assignNames Γ) b = true) : Samples.accepts p :=
  realize cΓ i b h

theorem diagramAcceptance : DiagramAcceptance :=
  fun {_ _} c _ _ {_} i b => realize c i b

theorem fixedReflection : Transfer.FixedReflection := fixed_of_diagrams diagramAcceptance

end P15.Diagrams
