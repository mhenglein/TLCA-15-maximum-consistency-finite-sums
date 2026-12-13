import P15.Cancel

/-! Finite completeness at the single Boolean result, even allowing
    arbitrary contexts, is equivalent to fixed reflection. -/
namespace P15.Tracking
open Tm SyntaxRel LongForms Guarded Support
variable {Γ : Cx} {A : Ty} {s t : Tm Γ A}

def BooleanReflection : Prop :=
  ∀ ⦃Γ⦄ ⦃b : Tm Γ two⦄, FiniteEq b yes → BetaEta b yes

def TreeReflection : Prop :=
  ∀ ⦃Γ⦄ ⦃b : Tm Γ two⦄, (∀ ⦃A⦄, Var Γ A → Simple A) →
    Tm Γ Z → Long b → FiniteEq b yes → BetaEta b yes

def Cancellation : Prop :=
  ∀ ⦃Γ A⦄ ⦃s t : Tm Γ A⦄,
    BetaEta (app (var .vz) (s.wk (B := .arr A two))) (app (var .vz) t.wk) →
    BetaEta s t

theorem fixed_boolean (h : Transfer.FixedReflection) : BooleanReflection := by
  intro Γ b e
  have d : SignedReflection := by
    intro Δ A s t m u
    obtain ⟨w,k⟩ := Transfer.markable m
    exact h w k ((Transfer.fixed_iff k).mpr (finite_iff_instances.mpr u))
  exact split_many (fun _ x y => boolean_atomCase x y) d (Γ.flatMap names ++ names two)
    b yes e (fun _ m => .inl m)

theorem finite_same {x y : Tm Γ two} (h : FiniteEq x y) :
    FiniteEq (Probes.same x y) yes := by
  have e := finite_candidate.replace
    (finite_candidate.refl (Probes.same (var .vz) (var (.vs .vz)) : Tm [two,two] two))
    (Sub.cons x (Sub.cons y .nil)) (Sub.cons y (Sub.cons y .nil)) (by
      intro A v
      cases v with
      | vz => exact h
      | vs w => cases w with
        | vz => exact finite_candidate.refl _
        | vs j => cases j)
  simp only [Probes.same,ite_sub,sub,Sub.cons,yes,no] at e
  exact finite_candidate.trans e (eta_finite ((equal_test y y).mp (.refl _)))

theorem observe_finite (h : FiniteEq s t) :
    FiniteEq (app (var .vz) (s.wk (B := .arr A two))) (app (var .vz) t.wk) :=
  finite_candidate.plug (.appR (var .vz : Tm (.arr A two :: Γ) _) .here) (finite_candidate.wk (B := .arr A two) h)

theorem tree_arrow (h : TreeReflection) : ArrowReflection := by
  intro A s t a e
  have k : ∀ ⦃B⦄, Var [Z] B → Simple B := by
    intro B v
    cases v with
    | vz => exact .point
    | vs w => cases w
  apply simple_cancel k a
  apply (equal_test _ _).mpr
  have c : ∀ ⦃B⦄, Var [.arr A two,Z] B → Simple B := by
    intro B v
    cases v with
    | vz => exact .arr a .tag
    | vs w => exact k w
  have d := finite_same (observe_finite e)
  obtain ⟨b,l,u⟩ := normalize (a := Simple.tag) (c := c) (s := Probes.same
    (app (var .vz) (s.wk (B := .arr A two))) (app (var .vz) t.wk))
  exact u.trans (h c (var (.vs .vz)) l (finite_candidate.trans (eta_finite u.symm) d))

theorem fixed_iff_tree : Transfer.FixedReflection ↔ TreeReflection :=
  ⟨fun h _ _ _ _ _ e => fixed_boolean h e,fun h => fixed_iff_arrow.mpr (tree_arrow h)⟩

theorem fixed_iff_boolean : Transfer.FixedReflection ↔ BooleanReflection :=
  ⟨fixed_boolean,fun h => fixed_iff_tree.mpr (fun _ _ _ _ _ e => h e)⟩

theorem maximum_iff_tree : Maximum BetaEta ↔ OtherAtom ∧ TreeReflection := by
  rw [Transfer.maximum_iff_fixed,atomCase_iff_other,fixed_iff_tree]

theorem finite_cancel (h : FiniteEq (app (var .vz) (s.wk (B := .arr A two)))
    (app (var .vz) t.wk)) : FiniteEq s t := by
  intro M m g
  letI := (present _ (m.ty A)).values.eq
  let l : D (A.inst M) → D two := fun u =>
    if (s.inst M).eval g = u then Sum.inl () else Sum.inr ()
  have e := h M m (g.push (A := (Ty.arr A two).inst M) l)
  simp only [inst,Var.inst,inst_wk,eval] at e
  change l ((s.inst M).wk.eval (g.push (A := .arr (A.inst M) two) l)) =
    l ((t.inst M).wk.eval (g.push (A := .arr (A.inst M) two) l)) at e
  erw [eval_wk,eval_wk] at e
  by_cases d : (s.inst M).eval g = (t.inst M).eval g
  · exact d
  · simp [l,d] at e

theorem cancel_atom (h : Cancellation) : AtomCase := by
  intro Γ A s t i a b
  have d := Seen.both (s := s) (t := t) (i := i) ⟨a,b⟩
  apply h
  have q := d .shift (var .vz : Tm (.arr A two :: Γ) _)
  rw [shift_eq,shift_eq,shift_eq] at q
  exact q.finish

theorem maximum_iff_cancel : Maximum BetaEta ↔ Cancellation ∧ BooleanReflection := by
  constructor
  · intro h
    exact ⟨fun _ _ _ _ e => maximum_iff_finite.mp h (finite_cancel (eta_finite e)),
      fixed_boolean (Transfer.maximum_iff_fixed.mp h).2⟩
  · rintro ⟨h,d⟩
    exact Transfer.maximum_iff_fixed.mpr ⟨cancel_atom h,fixed_iff_boolean.mpr d⟩

end P15.Tracking
