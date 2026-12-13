import P15.Ground

namespace P15
open Tm
variable {Γ Δ : Cx} {A B : Ty}

def iteTm (p : Tm Γ two) (s t : Tm Γ A) : Tm Γ A := split p s.wk t.wk

theorem iteLeft (u : Tm Γ .one) (s t : Tm Γ A) :
    BetaEta (iteTm (.left u) s t) s := by
  have e := Conv.leftβ (e := true) u s.wk (t.wk (B := .one))
  rw [dropBinder] at e
  exact e

theorem iteRight (u : Tm Γ .one) (s t : Tm Γ A) :
    BetaEta (iteTm (.right u) s t) t := by
  have e := Conv.rightβ (e := true) u (s.wk (B := .one)) t.wk
  rw [dropBinder] at e
  exact e

theorem iteScrut {p q : Tm Γ two} (s t : Tm Γ A) (e : BetaEta p q) :
    BetaEta (iteTm p s t) (iteTm q s t) := Conv.plug (.scrut .here s.wk t.wk) e

theorem ite_sub (p : Tm Γ two) (s t : Tm Γ A) (σ : Sub Γ Δ) :
    (iteTm p s t).sub σ = iteTm (p.sub σ) (s.sub σ) (t.sub σ) := by
  simp only [iteTm, sub, wk_sub]

theorem ite_wk (p : Tm Γ two) (s t : Tm Γ A) :
    (iteTm p s t).wk (B := B) = iteTm p.wk s.wk t.wk := by
  rw [← shift_eq, ite_sub, shift_eq, shift_eq, shift_eq]

/-- Push a case through application, on either side. -/
theorem moveCaseArg (p : Tm Γ two) (f : Tm Γ (.arr A B)) (x y : Tm Γ A) :
    BetaEta (iteTm p (app f x) (app f y)) (app f (iteTm p x y)) := by
  let u : Tm (two :: Γ) two := .var .vz
  have e : BetaEta (iteTm u (app f.wk x.wk) (app f.wk y.wk))
      (app f.wk (iteTm u x.wk y.wk)) := by
    apply sum_cases <;>
      simp only [via, ite_sub, sub, wk_cons, shift_eq, u, Sub.cons]
    · exact (iteLeft _ _ _).trans ((theory true).applyBoth (.refl _) (iteLeft _ _ _)).symm
    · exact (iteRight _ _ _).trans ((theory true).applyBoth (.refl _) (iteRight _ _ _)).symm
  have k := betaEta_sub e (Sub.cons p .ids)
  simp only [ite_sub, sub, wk_cons, sub_ids, u, Sub.cons] at k
  exact k

theorem moveCaseFun (p : Tm Γ two) (f g : Tm Γ (.arr A B)) (x : Tm Γ A) :
    BetaEta (app (iteTm p f g) x) (iteTm p (app f x) (app g x)) := by
  let u : Tm (two :: Γ) two := .var .vz
  have e : BetaEta (app (iteTm u f.wk g.wk) x.wk)
      (iteTm u (app f.wk x.wk) (app g.wk x.wk)) := by
    apply sum_cases <;>
      simp only [via, ite_sub, sub, wk_cons, shift_eq, u, Sub.cons]
    · exact ((theory true).applyBoth (iteLeft _ _ _) (.refl _)).trans (iteLeft _ _ _).symm
    · exact ((theory true).applyBoth (iteRight _ _ _) (.refl _)).trans (iteRight _ _ _).symm
  have k := betaEta_sub e (Sub.cons p .ids)
  simp only [ite_sub, sub, wk_cons, sub_ids, u, Sub.cons] at k
  exact k

/-- If p is false whenever the argument type is available, a function on
    that type cannot make a distinction under the guard p. -/
theorem maskedFunction (p : Tm Γ two) (f g : Tm Γ (.arr A B))
    (h : BetaEta (p.wk (B := A)) no) : BetaEta (iteTm p f g) g := by
  refine (Conv.arrη rfl _).trans ((lamCongr ?_).trans (Conv.arrη rfl g).symm)
  rw [ite_wk]
  exact (moveCaseFun _ _ _ _).trans ((iteScrut _ _ h).trans (iteRight _ _ _))

def hit (a b : Tm Γ two) : Tm Γ two := iteTm a (iteTm b no yes) no

theorem hit_sub (a b : Tm Γ two) (σ : Sub Γ Δ) :
    (hit a b).sub σ = hit (a.sub σ) (b.sub σ) := by
  unfold hit; rw [ite_sub, ite_sub]; rfl

theorem hit_same (a b : Tm Γ two) (h : BetaEta a b) : BetaEta (hit a b) no := by
  have eq : BetaEta (hit (Γ := [two]) (var .vz) (var .vz)) no := by
    apply ground_complete (by simp [GroundCtx, two, Ty.ground]) (by exact ⟨trivial,trivial⟩)
    intro g
    simp only [hit, iteTm, yes, no, eval, eval_wk]
    cases g .vz <;> rfl
  have k := betaEta_sub eq (Sub.cons b Sub.nil)
  rw [hit_sub] at k
  exact (iteScrut _ _ h).trans k

theorem gated_hit (p a b : Tm Γ two) (h : BetaEta (iteTm p a b) b) :
    BetaEta (iteTm p (hit a b) no) no := by
  let l : Tm [two,two,two] two := var .vz
  let m : Tm [two,two,two] two := var (.vs .vz)
  let n : Tm [two,two,two] two := var (.vs (.vs .vz))
  have eq : BetaEta (iteTm l (hit m n) no) (hit (iteTm l m n) n) := by
    apply ground_complete (by simp [GroundCtx, two, Ty.ground]) (by exact ⟨trivial,trivial⟩)
    intro g
    simp only [hit, iteTm, yes, no, eval_wk, eval, l, m, n]
    cases g .vz <;> cases g (.vs (.vs .vz)) <;> rfl
  have k := betaEta_sub eq (Sub.cons p (Sub.cons a (Sub.cons b Sub.nil)))
  simp only [ite_sub, hit_sub] at k
  exact k.trans (hit_same _ _ h)

end P15
