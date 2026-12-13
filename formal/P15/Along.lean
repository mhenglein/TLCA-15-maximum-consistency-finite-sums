import P15.Tracking

/-! Equation on the left branch of a test in the same context.
    The test and the two terms share a single substitution. -/
namespace P15.Tracking
open Tm LongForms SyntaxRel
variable {Γ Δ Θ : Cx} {A B : Ty} {i : Nat}
variable {p q : Tm Γ two} {s t u : Tm Γ A}

def Along (p : Tm Γ two) (s t : Tm Γ A) : Prop :=
  ∀ z, BetaEta (iteTm p s z) (iteTm p t z)

theorem Along.of (e : BetaEta s t) : Along p s t :=
  fun _ => ite_congr _ e (.refl _)

theorem Along.refl (s : Tm Γ A) : Along p s s := .of (.refl _)

theorem Along.symm (h : Along p s t) : Along p t s := fun z => (h z).symm
theorem Along.trans (h : Along p s t) (k : Along p t u) : Along p s u :=
  fun z => (h z).trans (k z)

theorem Along.finish (h : Along yes s t) : BetaEta s t :=
  (iteLeft star s s).symm.trans ((h s).trans (iteLeft star t s))

theorem stay (p : Tm Γ two) (s : Tm Γ A) : BetaEta (iteTm p s s) s := by
  have h := observe (s.wk (B := two)) p yes no
  rw [dropBinder,dropBinder,dropBinder] at h
  exact h.symm

theorem replace_inner (p : Tm Γ two) (a b z : Tm Γ A) :
    BetaEta (iteTm p (iteTm p a b) z) (iteTm p a z) := by
  let x : Tm (two :: Γ) two := var .vz
  have k : BetaEta (iteTm x (iteTm x a.wk b.wk) z.wk) (iteTm x a.wk z.wk) := by
    apply sum_cases <;> simp only [via,ite_sub,x,sub,Sub.cons,wk_cons,shift_eq]
    · exact (iteLeft _ _ _).trans ((iteLeft _ _ _).trans (iteLeft _ _ _).symm)
    · exact (iteRight _ _ _).trans (iteRight _ _ _).symm
  have e := betaEta_sub k (Sub.cons p .ids)
  simp only [ite_sub,x,sub,Sub.cons,wk_cons,sub_ids] at e
  exact e

theorem Along.eq (h : Along p s t) : BetaEta (iteTm p s t) t :=
  (h t).trans (stay p t)

theorem Along.mk (h : BetaEta (iteTm p s t) t) : Along p s t :=
  fun z => (replace_inner p s t z).symm.trans (ite_congr _ h (.refl _))

theorem Along.sub (h : Along p s t) (σ : Sub Γ Δ) :
    Along (p.sub σ) (s.sub σ) (t.sub σ) := by
  have e := betaEta_sub h.eq σ
  rw [ite_sub] at e
  exact .mk e

theorem Along.wk (h : Along p s t) : Along (p.wk (B := B)) s.wk t.wk := by
  rw [← shift_eq,← shift_eq,← shift_eq]
  exact h.sub _

theorem Along.inst (h : Along p s t) (M : Assignment) :
    Along (p.inst M) (s.inst M) (t.inst M) := by
  have e := ambiguous true M h.eq
  simp only [iteTm,Tm.inst,inst_wk] at e
  exact .mk e

theorem Along.guard (h : Along p s t) (e : BetaEta q p) : Along q s t :=
  fun z => (iteScrut _ _ e).trans ((h z).trans (iteScrut _ _ e).symm)

theorem Along.use (h : Along p s t) (f : Tm (A :: Γ) B) :
    Along p (f.fill s) (f.fill t) :=
  .mk ((observe _ _ _ _).symm.trans (change_input f h.eq .ids))

theorem Along.app {f g : Tm Γ (.arr A B)} (h : Along p f g) (k : Along p s t) :
    Along p (Tm.app f s) (Tm.app g t) := by
  have a := h.use (Tm.app (var .vz) s.wk)
  have b := k.use (Tm.app g.wk (var .vz))
  simp only [fill,Tm.sub,wk_cons,sub_ids,Sub.cons] at a b
  exact a.trans b

theorem Along.abs {f g : Tm (A :: Γ) B} (h : Along p.wk f g) :
    Along p (lam f) (lam g) := by
  apply Along.mk
  refine (Conv.arrη rfl _).trans ((lamCongr ?_).trans (Conv.arrη rfl _).symm)
  rw [ite_wk]
  refine (moveCaseFun _ _ _ _).trans ?_
  have e (x : Tm (A :: Γ) B) :
      BetaEta (Tm.app x.lam.wk (var .vz : Tm (A :: Γ) A)) x := by
    have k := Conv.appβ (e := true) (x.under A) (var .vz)
    rw [under_fill,via_var] at k
    exact k
  exact (ite_congr _ (e f) (e g)).trans (h.eq.trans (e g).symm)

theorem Along.impossible (h : Along p yes no) (s t : Tm Γ A) : Along p s t := by
  have d := h.use (iteTm (var .vz) s.wk t.wk)
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons] at d
  exact (Along.of (iteLeft star _ _).symm).trans (d.trans (.of (iteRight _ _ _)))

theorem pivot (p q : Tm Γ two) (s t z : Tm Γ A) :
    BetaEta (iteTm p (iteTm q s t) z)
      (iteTm q (iteTm p s z) (iteTm p t z)) := by
  have k := observe (iteTm p.wk (var .vz) z.wk) q s t
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons] at k
  exact k

theorem refine_gate (q p r : Tm Γ two) (x z : Tm Γ A) :
    BetaEta (iteTm (iteTm q p r) x z) (iteTm q (iteTm p x z) (iteTm r x z)) := by
  have k := observe (iteTm (var .vz) x.wk z.wk) q p r
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons] at k
  exact k

theorem Along.left (h : Along p (iteTm q s t) u) : Along (iteTm q p no) s u := by
  intro z
  have a := pivot p q s t z
  have l (x : Tm Γ A) : BetaEta (iteTm (iteTm q p no) x z) (iteTm q (iteTm p x z) z) :=
    (refine_gate _ _ _ _ _).trans (ite_congr _ (.refl _) (iteRight _ _ _))
  exact (l s).trans ((replace_inner q _ (iteTm p t z) _).symm.trans
    ((ite_congr _ (a.symm.trans (h z)) (.refl _)).trans (l u).symm))

theorem Along.right (h : Along p (iteTm q s t) u) : Along (iteTm q no p) t u := by
  intro z
  have a := pivot p q s t z
  have l (x : Tm Γ A) : BetaEta (iteTm (iteTm q no p) x z) (iteTm q z (iteTm p x z)) :=
    (refine_gate _ _ _ _ _).trans (ite_congr _ (iteRight _ _ _) (.refl _))
  exact (l t).trans ((Guarded.ite_flat q _ (iteTm p s z) _).symm.trans
    ((ite_congr _ (.refl _) (a.symm.trans (h z))).trans (l u).symm))

theorem Along.join (l : Along (iteTm q p no) s u) (r : Along (iteTm q no p) t u) :
    Along p (iteTm q s t) u := by
  apply Along.mk
  have a := (refine_gate _ _ _ _ _).symm.trans l.eq
  have b := (refine_gate _ _ _ _ _).symm.trans r.eq
  have c : BetaEta (iteTm q (iteTm p s u) u) u :=
    (ite_congr _ (.refl _) (iteRight star s u).symm).trans a
  have d : BetaEta (iteTm q u (iteTm p t u)) u :=
    (ite_congr _ (iteRight star t u).symm (.refl _)).trans b
  exact (pivot _ _ _ _ _).trans ((replace_inner q _ u _).symm.trans
    ((ite_congr _ c (.refl _)).trans d))

end P15.Tracking
