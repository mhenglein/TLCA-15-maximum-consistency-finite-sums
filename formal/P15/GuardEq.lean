import P15.TermOps

/-! Conditional equations. The same guard may be instantiated
    independently of the terms being compared. -/
namespace P15.Guarded
open Tm SyntaxRel
variable {Ω Γ Δ Θ : Cx} {A B : Ty} {c : Tm Ω two}

def EqAt (c : Tm Ω two) : Rel := fun {Γ A} x y =>
  ∀ ⦃Δ⦄ (ρ : Sub Ω Δ) (σ : Sub Γ Δ) (z : Tm Δ A),
    BetaEta (iteTm (c.sub ρ) z (x.sub σ)) (iteTm (c.sub ρ) z (y.sub σ))

def Kills (c : Tm Ω two) (A : Ty) := BetaEta (c.wk (B := A)) yes

theorem Kills.force (h : Kills c A) (ρ : Sub Ω Δ) (x : Tm Δ A) :
    BetaEta (c.sub ρ) yes := by
  have k := betaEta_sub h (Sub.cons x ρ)
  rw [wk_cons] at k
  exact k

variable {s t u : Tm Γ A}

theorem EqAt.of (e : BetaEta s t) : EqAt c s t :=
  fun _ _ σ _ => LongForms.ite_congr _ (.refl _) (betaEta_sub e σ)

theorem EqAt.refl (s : Tm Γ A) : EqAt c s s := .of (.refl _)

theorem EqAt.symm (e : EqAt c s t) : EqAt c t s :=
  fun _ ρ σ z => (e ρ σ z).symm

theorem EqAt.trans (e : EqAt c s t) (d : EqAt c t u) : EqAt c s u :=
  fun _ ρ σ z => (e ρ σ z).trans (d ρ σ z)

theorem EqAt.sub (e : EqAt c s t) (σ : Sub Γ Δ) : EqAt c (s.sub σ) (t.sub σ) := by
  intro Θ ρ τ z
  rw [sub_sub,sub_sub]
  exact e ρ _ z

theorem EqAt.dead (h : Kills c B) (x : Tm Γ B) : EqAt c s t := by
  intro Δ ρ σ z
  have k := h.force ρ (x.sub σ)
  have d (a : Tm Δ A) : BetaEta (iteTm (c.sub ρ) z a) z :=
    (iteScrut _ _ k).trans (iteLeft _ _ _)
  exact (d _).trans (d _).symm

theorem ite_flat (p : Tm Γ two) (z a b : Tm Γ A) :
    BetaEta (iteTm p z (iteTm p a b)) (iteTm p z b) := by
  let x : Tm (two :: Γ) two := var .vz
  have k : BetaEta (iteTm x z.wk (iteTm x a.wk b.wk)) (iteTm x z.wk b.wk) := by
    apply sum_cases <;> simp only [via,ite_sub,x,sub,Sub.cons,wk_cons,shift_eq]
    · exact (iteLeft _ _ _).trans (iteLeft _ _ _).symm
    · exact (iteRight _ _ _).trans ((iteRight _ _ _).trans (iteRight _ _ _).symm)
  have e := betaEta_sub k (Sub.cons p .ids)
  simp only [ite_sub,x,sub,Sub.cons,wk_cons,sub_ids] at e
  exact e

theorem EqAt.use (e : EqAt c s t) (f : Tm (A :: Δ) B) (σ : Sub Δ Γ) :
    EqAt c (SyntaxRel.run f σ s) (SyntaxRel.run f σ t) := by
  intro Θ ρ τ z
  rw [run_sub,run_sub]
  let g := f.sub ((σ.comp τ).up A)
  let p := c.sub ρ
  let a := s.sub τ
  let b := t.sub τ
  have d (v : Tm Θ A) :
      BetaEta (iteTm p z (g.fill (iteTm p a v))) (iteTm p z (g.fill v)) :=
    (LongForms.ite_congr p (.refl _) (LongForms.observe g p a v)).trans (ite_flat _ _ _ _)
  have h := (d a).symm.trans ((LongForms.ite_congr p (.refl _)
    (change_input g (e ρ τ a) .ids)).trans (d b))
  unfold g at h
  rw [fill_up,fill_up] at h
  exact h

theorem EqAt.pair {p q : Tm Γ B} (a : EqAt c s t) (b : EqAt c p q) :
    EqAt c (.pair s p) (.pair t q) := by
  have l := a.use (Tm.pair (var .vz) p.wk) .ids
  have r := b.use (Tm.pair t.wk (var .vz)) .ids
  simp only [SyntaxRel.run,Tm.sub,wk_cons,sub_ids,Sub.cons] at l r
  exact l.trans r

theorem EqAt.ext {f g : Tm Γ (.arr A B)}
    (p : EqAt c (app f.wk (var .vz)) (app g.wk (var .vz))) : EqAt c f g := by
  intro Δ ρ σ z
  refine (Conv.arrη rfl _).trans (Conv.trans (lamCongr ?_) (Conv.arrη rfl _).symm)
  let x : Tm (A :: Δ) A := var .vz
  have k := p (ρ.comp .shift) (σ.up _) (app z.wk x)
  have shift : c.sub (ρ.comp (Sub.shift (A := A))) = (c.sub ρ).wk := by
    rw [← sub_sub,shift_eq]
  simp only [shift,Tm.sub,wk_sub,Sub.up] at k
  rw [ite_wk,ite_wk]
  exact (moveCaseFun _ _ _ _).trans (k.trans (moveCaseFun _ _ _ _).symm)

theorem close_guard (e : EqAt c c yes) : BetaEta c yes := by
  have k := e .ids .ids yes
  rw [sub_ids,sub_ids] at k
  let x : Tm [two] two := var .vz
  have d : BetaEta x (iteTm x yes x) := by
    apply ground_complete (by simp [GroundCtx,two,Ty.ground]) (by exact ⟨trivial,trivial⟩)
    intro g
    simp only [x,iteTm,eval,eval_wk]
    cases g .vz <;> rfl
  have v : BetaEta (iteTm x yes yes) yes := by
    apply ground_complete (by simp [GroundCtx,two,Ty.ground]) (by exact ⟨trivial,trivial⟩)
    intro g
    simp only [x,iteTm,eval,eval_wk]
    cases g .vz <;> rfl
  have u := betaEta_sub d (.cons c .nil)
  have w := betaEta_sub v (.cons c .nil)
  simp only [ite_sub,x,sub,Sub.cons] at u w
  exact u.trans (k.trans w)

theorem EqAt.unconditional (p : EqAt (no (Γ := [])) s t) : BetaEta s t := by
  have k := p .nil .ids s
  rw [sub_ids,sub_ids] at k
  exact (iteRight star s s).symm.trans (k.trans (iteRight star s t))

theorem EqAt.applyArg (h : EqAt c s t) (f : Tm Γ (.arr A B)) :
    EqAt c (app f s) (app f t) := by
  have e := h.use (app f.wk (var .vz)) .ids
  simp only [SyntaxRel.run,Tm.sub,wk_cons,sub_ids,Sub.cons] at e
  exact e

theorem EqAt.inl (h : EqAt c s t) : EqAt c (left (B := B) s) (left t) :=
  h.use (left (B := B) (var .vz)) .ids

theorem EqAt.inr (h : EqAt c s t) : EqAt c (right (A := B) s) (right t) :=
  h.use (right (A := B) (var .vz)) .ids

theorem EqAt.bySum {C : Ty} (s t : Tm (.sum A B :: Γ) C)
    (p : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A),
      EqAt c (SyntaxRel.run s σ (left x)) (SyntaxRel.run t σ (left x)))
    (q : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ B),
      EqAt c (SyntaxRel.run s σ (right x)) (SyntaxRel.run t σ (right x))) :
    EqAt c s t := by
  intro Δ ρ σ z
  let τ : Sub Γ Δ := fun _ x => σ (.vs x)
  have e : BetaEta (iteTm (c.sub ρ).wk z.wk (s.sub (τ.up _)))
      (iteTm (c.sub ρ).wk z.wk (t.sub (τ.up _))) := by
    apply sum_cases <;> simp only [via,ite_sub,wk_cons,shift_eq]
    · have h := p (τ.comp .shift) (var .vz) (ρ.comp .shift) .ids z.wk
      rw [← sub_sub,shift_eq,sub_ids,sub_ids] at h
      erw [← run_under,← run_under] at h
      exact h
    · have h := q (τ.comp .shift) (var .vz) (ρ.comp .shift) .ids z.wk
      rw [← sub_sub,shift_eq,sub_ids,sub_ids] at h
      erw [← run_under,← run_under] at h
      exact h
  have k := betaEta_sub e (.cons (σ .vz) .ids)
  simp only [ite_sub,wk_cons,sub_ids] at k
  have d (f : Tm (.sum A B :: Γ) C) : (f.sub (τ.up _)).fill (σ .vz) = f.sub σ := by
    rw [fill_up,Sub.eta]
  have a := d s
  have b := d t
  unfold fill at a b
  rw [a,b] at k
  exact k

end P15.Guarded
