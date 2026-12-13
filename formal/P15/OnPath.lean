import P15.Paths

/-! Restrictions of equations to stronger conditions. -/
namespace P15.Tracking
open Tm Guarded LongForms
variable {Γ Δ : Cx} {A B C : Ty}
variable {s t u : Tm Γ A} {p q r : Tm Γ two}

abbrev Below (q p : Tm Γ two) := Along q p yes

theorem tag_id (q : Tm Γ two) : BetaEta (iteTm q yes no) q := by
  have d := sum_expand (var .vz : Tm (two :: Γ) two) q
  have l : BetaEta (left (var .vz) : Tm (.one :: Γ) two) yes :=
    .plug (.left (C := .one) .here) (.oneη rfl _)
  have r : BetaEta (right (var .vz) : Tm (.one :: Γ) two) no :=
    .plug (.right (B := .one) .here) (.oneη rfl _)
  exact (d.trans (splitCongr l r)).symm

theorem Below.le (p : Tm Γ two) : Below p p := by
  have e := replace_inner p yes no yes
  have h := tag_id p
  exact Along.mk ((ite_congr p h.symm (.refl _)).trans (e.trans (stay _ _)))

theorem Along.restrict (h : Along p s t) (b : Below q p) : Along q s t := by
  have d := b.use (iteTm (var .vz) s.wk t.wk)
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons] at d
  exact (Along.of (iteLeft star _ _).symm).trans (d.symm.trans (.of h.eq))

abbrev thenAt (p q : Tm Γ two) := iteTm q p no
abbrev elseAt (p q : Tm Γ two) := iteTm q no p

theorem Along.branchL (d : Along p s t) (q : Tm Γ two) : Along (thenAt p q) s t :=
  ((Along.of (stay q s)).trans d).left

theorem Along.branchR (d : Along p s t) (q : Tm Γ two) : Along (elseAt p q) s t :=
  ((Along.of (stay q s)).trans d).right

theorem Along.litL (p q : Tm Γ two) : Along (thenAt p q) q yes := by
  have h := tag_id q
  exact (Along.of (p := p) h).left.symm

theorem Along.litR (p q : Tm Γ two) : Along (elseAt p q) q no := by
  have h := tag_id q
  exact (Along.of (p := p) h).right.symm

theorem Along.cases (a : Along (thenAt p q) s t) (b : Along (elseAt p q) s t) :
    Along p s t := (Along.of (stay q s).symm).trans (.join a b)

theorem Below.meetL (d : Below r p) (e : Along r q yes) : Below r (thenAt p q) := by
  have h := e.use (iteTm (var .vz) p.wk no)
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons,yes,no] at h
  exact h.trans ((Along.of (iteLeft star _ _)).trans d)

theorem Below.meetR (d : Below r p) (e : Along r q no) : Below r (elseAt p q) := by
  have h := e.use (iteTm (var .vz) no p.wk)
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons,no] at h
  exact h.trans ((Along.of (iteRight star _ _)).trans d)

theorem Along.rename (d : Along p s t) (ρ : Ren Γ Δ) : Along (p.ren ρ) (s.ren ρ) (t.ren ρ) := by
  rw [as_sub,as_sub,as_sub]
  exact d.sub _

theorem Seen.sub (h : Seen p s t) (σ : Sub Γ Δ) :
    Seen (p.sub σ) (s.sub σ) (t.sub σ) := by
  intro Θ τ k
  rw [sub_sub,sub_sub,sub_sub]
  exact h _ _

theorem Seen.restrict (h : Seen p s t) (b : Below q p) : Seen q s t :=
  fun _ σ k => (h σ k).restrict (b.sub σ)

theorem Seen.adjust {x y : Tm Γ A} (h : Seen p s t) (a : Along p x s) (b : Along p y t) :
    Seen p x y := by
  intro Δ σ k
  exact ((Along.refl k).app (a.sub σ)).trans ((h σ k).trans ((Along.refl k).app (b.sub σ).symm))

theorem Seen.use (h : Seen p s t) (f : Tm (A :: Γ) B) :
    Seen p (f.fill s) (f.fill t) := by
  intro Δ σ k
  let g := f.sub (σ.up A)
  have e := h σ (lam (Tm.app k.wk g))
  have c (a : Tm Γ A) : BetaEta (app (lam (Tm.app k.wk g)) (a.sub σ))
      (app k ((f.fill a).sub σ)) := by
    refine (Conv.appβ _ _).trans ?_
    unfold g
    change BetaEta (app (k.wk.fill _) ((f.sub _).fill _)) _
    rw [dropBinder,fill_up]
    have v : (Sub.cons a .ids).comp σ = Sub.cons (a.sub σ) σ := by
      funext _ z
      cases z <;> rfl
    rw [fill,sub_sub,v]
    exact .refl _
  exact (Along.of (c s).symm).trans (e.trans (.of (c t)))

end P15.Tracking
