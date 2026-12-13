import P15.Computable

/-! Fundamental lemma with no signs or type restrictions. -/
namespace P15.Tracking
open Tm Guarded LongForms
variable {Γ Δ Θ : Cx} {A B C : Ty} {F : Local}
variable {p : Tm Γ two} {q : Tm Δ two} {r : Tm Θ two}

theorem Along.split {x y : Tm Γ (.sum A B)} (e : Along p x y)
    (l : Tm (A :: Γ) C) (u : Tm (B :: Γ) C) :
    Along p (Tm.split x l u) (Tm.split y l u) := by
  have h := e.use (SyntaxRel.casesMap l u)
  rw [cases_fill,cases_fill] at h
  exact h

theorem Laws.injectL (c : Laws F) {x : Tm Γ A} (d : Computable F p x) :
    Computable F p (left (B := B) x) := by
  constructor
  · intro Δ ρ q e _ a
    exact c.liftBack (.of (.leftβ _ _ _)) (c.liftMove e d)
  · intro Δ ρ q e h b
    have k : Along q (tag (left (B := B) (x.ren ρ))) yes := .of (.leftβ _ _ _)
    exact c.liftEmpty _ (k.symm.trans h)

theorem Laws.injectR (c : Laws F) {x : Tm Γ B} (d : Computable F p x) :
    Computable F p (right (A := A) x) := by
  constructor
  · intro Δ ρ q e h a
    have k : Along q (tag (right (A := A) (x.ren ρ))) no := .of (.rightβ _ _ _)
    exact c.liftEmpty _ (h.symm.trans k)
  · intro Δ ρ q e _ b
    exact c.liftBack (.of (.rightβ _ _ _)) (c.liftMove e d)

def Supplies (F : Local) (q : Tm Δ two) (σ : Sub Γ Δ) :=
  ∀ ⦃A⦄ (x : Var Γ A), Computable F q (σ x)

theorem Supplies.extend {σ : Sub Γ Δ} (h : Supplies F q σ) (c : Laws F)
    {ρ : Ren Δ Θ} (d : Next q ρ r) {x : Tm Θ A} (k : Computable F r x) :
    Supplies F r (.cons x (σ.thenRen ρ)) := by
  intro B v
  cases v with
  | vz => exact k
  | vs y => exact c.liftMove d (h y)

theorem preserve (c : Laws F) (s : Tm Γ A) (σ : Sub Γ Δ) (h : Supplies F q σ) :
    Computable F q (s.sub σ) := by
  induction s generalizing Δ with
  | var v => exact h v
  | star => trivial
  | abort z _ => exact c.liftEmpty _ (.of (.zeroη rfl (z.sub σ) _ _))
  | pair _ _ i j =>
    exact ⟨c.liftBack (.of (.fstβ _ _)) (i σ h),c.liftBack (.of (.sndβ _ _)) (j σ h)⟩
  | fst _ i => exact (i σ h).1
  | snd _ i => exact (i σ h).2
  | left _ i => exact c.injectL (i σ h)
  | right _ i => exact c.injectR (i σ h)
  | app _ _ i j =>
    have k := i σ h rid (Next.refl q) _ (j σ h)
    unfold rid at k
    rw [ren_id] at k
    exact k
  | lam s i =>
    intro Θ ρ r d x k
    simp only [sub,ren,sub_ren,Sub.up_ren]
    apply c.liftBack (.of (.appβ _ _))
    rw [fill_up]
    exact i _ (h.extend c d k)
  | @split Γ A B C x l u i j k =>
    let y := x.sub σ
    have a := i σ h
    apply c.liftCover y
    · let v := getL y.wk (var .vz : Tm (A :: Δ) _)
      have g := a.1 _ (nextL q y) (selectL q y) (var .vz)
      change Computable F _ ((Tm.split y (l.sub (σ.up A)) (u.sub (σ.up B))).ren bump)
      rw [ren]
      apply c.liftBack (((selectL q y).asLeft (var .vz)).symm.split _ _)
      apply c.liftBack (.of (.leftβ v _ _))
      rw [sub_ren,Sub.up_ren,fill_up]
      exact j _ (h.extend c (nextL q y) g)
    · let v := getR y.wk (var .vz : Tm (B :: Δ) _)
      have g := a.2 _ (nextR q y) (selectR q y) (var .vz)
      change Computable F _ ((Tm.split y (l.sub (σ.up A)) (u.sub (σ.up B))).ren bump)
      rw [ren]
      apply c.liftBack (((selectR q y).asRight (var .vz)).symm.split _ _)
      apply c.liftBack (.of (.rightβ v _ _))
      rw [sub_ren,Sub.up_ren,fill_up]
      exact k _ (h.extend c (nextR q y) g)

theorem evaluate (c : Laws F) (s : Tm Γ A) (p : Tm Γ two)
    (v : ∀ ⦃B⦄ (x : Var Γ B), Computable F p (var x)) : Computable F p s := by
  have h := preserve c s .ids (q := p) v
  rw [sub_ids] at h
  exact h

end P15.Tracking
