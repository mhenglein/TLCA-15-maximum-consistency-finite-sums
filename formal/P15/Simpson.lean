import P15.FromReflection
import P15.Solution

/-! Simpson's semantic formulation. The syntactic maximum was proved
    independently of category theory. It suffices to apply its upper
    bound to the theory of any one non-preorder. -/
namespace P15
universe u v w z

theorem BCCC.completeness (C : BCCC) (h : ¬ C.Thin) : C.Valid = BetaEta :=
  C.of_maximum Diagrams.fullMaximum h

theorem identification : Categorical.{u,v} = BetaEta :=
  identification_of_maximum Diagrams.fullMaximum

/-- Simpson's main question, including consistency of the maximum. -/
theorem simpson : Maximum Categorical.{u,v} := by
  rw [identification]
  exact Diagrams.fullMaximum

theorem simpson_maximal : Maximal Categorical.{u,v} := simpson.maximal

/-- The single-category formulation allows different universe sizes
    for the given category and for the universal theory. -/
theorem BCCC.exact_theory (C : BCCC) (h : ¬ C.Thin) : C.Valid = Categorical.{u,v} :=
  (C.completeness h).trans identification.symm

/-- Every β certificate separates with the *same* type substitution
    in every non-preorder. The assignment V for any auxiliary atoms
    is arbitrary. The argument uses no maximum theorem. -/
theorem Separator.distinguishes {Γ A} {s t : Tm Γ A} {M : Assignment}
    (w : Separator M s t) (C : BCCC) (h : ¬ C.Thin) (V : Nat → C.Obj) :
    C.den (C.reassign V M) s ≠ C.den (C.reassign V M) t := by
  intro e
  have p : C.den V (s.inst M) = C.den V (t.inst M) :=
    eq_of_heq ((C.den_inst V M s).trans ((heq_of_eq e).trans (C.den_inst V M t).symm))
  have q : C.den V (yes (Γ := [])) = C.den V no :=
    (C.sound V w.l).symm.trans ((C.preserve V w.hole p).trans (C.sound V w.r))
  exact h (C.total_iff.mp (C.theory.collapse dropBinder (fun _ => q)))

/-- A single ground substitution witnesses failure of universal
    validity simultaneously in all non-preorders. -/
theorem uniform_separation {Γ A} {s t : Tm Γ A} (ne : ¬ Categorical.{u,v} s t) :
    ∃ M, GroundMap M ∧ ∀ C : BCCC.{w,z}, ¬ C.Thin → ∀ V : Nat → C.Obj,
      C.den (C.reassign V M) s ≠ C.den (C.reassign V M) t := by
  obtain ⟨M,m,⟨d⟩⟩ := Witness.positive (s := s) (t := t) (fun e => ne (fun C V => C.sound V e))
  exact ⟨M,m,d.distinguishes⟩

end P15
