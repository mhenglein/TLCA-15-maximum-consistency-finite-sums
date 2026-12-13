import P15.Bridge

namespace P15
variable {Γ Δ Ξ : Cx} {A B : Ty}

/- Composition in the four possible orders. -/

def Ren.comp (ρ : Ren Γ Δ) (τ : Ren Δ Ξ) : Ren Γ Ξ := fun _ x => τ (ρ x)
def Ren.thenSub (ρ : Ren Γ Δ) (σ : Sub Δ Ξ) : Sub Γ Ξ := fun _ x => σ (ρ x)
def Sub.thenRen (σ : Sub Γ Δ) (ρ : Ren Δ Ξ) : Sub Γ Ξ := fun _ x => (σ x).ren ρ
def Sub.comp (σ : Sub Γ Δ) (τ : Sub Δ Ξ) : Sub Γ Ξ := fun _ x => (σ x).sub τ

theorem Ren.up_comp (ρ : Ren Γ Δ) (τ : Ren Δ Ξ) (A : Ty) :
    (ρ.up A).comp (τ.up A) = (ρ.comp τ).up A := by
  funext _ x
  cases x <;> rfl

theorem Tm.ren_ren (t : Tm Γ A) (ρ : Ren Γ Δ) (τ : Ren Δ Ξ) :
    (t.ren ρ).ren τ = t.ren (ρ.comp τ) := by
  induction t generalizing Δ Ξ <;> simp only [ren, *, Ren.up_comp] <;> rfl

theorem Ren.up_sub (ρ : Ren Γ Δ) (σ : Sub Δ Ξ) (A : Ty) :
    (ρ.up A).thenSub (σ.up A) = (ρ.thenSub σ).up A := by
  funext _ x
  cases x <;> rfl

theorem Tm.ren_sub (t : Tm Γ A) (ρ : Ren Γ Δ) (σ : Sub Δ Ξ) :
    (t.ren ρ).sub σ = t.sub (ρ.thenSub σ) := by
  induction t generalizing Δ Ξ <;> simp only [ren, sub, *, Ren.up_sub] <;> rfl

theorem Tm.wk_ren (t : Tm Γ A) (ρ : Ren Γ Δ) (B : Ty) :
    t.wk.ren (ρ.up B) = (t.ren ρ).wk := by
  simp only [wk, ren_ren]
  rfl

theorem Sub.up_ren (σ : Sub Γ Δ) (ρ : Ren Δ Ξ) (A : Ty) :
    (σ.up A).thenRen (ρ.up A) = (σ.thenRen ρ).up A := by
  funext _ x
  cases x with
  | vz => rfl
  | vs y => exact (σ y).wk_ren ρ A

theorem Tm.sub_ren (t : Tm Γ A) (σ : Sub Γ Δ) (ρ : Ren Δ Ξ) :
    (t.sub σ).ren ρ = t.sub (σ.thenRen ρ) := by
  induction t generalizing Δ Ξ <;> simp only [ren, sub, *, Sub.up_ren] <;> rfl

theorem Tm.wk_sub (t : Tm Γ A) (σ : Sub Γ Δ) (B : Ty) :
    t.wk.sub (σ.up B) = (t.sub σ).wk := by
  simp only [wk, ren_sub, sub_ren]
  rfl

theorem Sub.up_comp (σ : Sub Γ Δ) (τ : Sub Δ Ξ) (A : Ty) :
    (σ.up A).comp (τ.up A) = (σ.comp τ).up A := by
  funext _ x
  cases x with
  | vz => rfl
  | vs y => exact (σ y).wk_sub τ A

theorem Tm.sub_sub (t : Tm Γ A) (σ : Sub Γ Δ) (τ : Sub Δ Ξ) :
    (t.sub σ).sub τ = t.sub (σ.comp τ) := by
  induction t generalizing Δ Ξ <;> simp only [sub, *, Sub.up_comp] <;> rfl

theorem Sub.ids_up (A : Ty) : (Sub.ids (Γ := Γ)).up A = .ids := by
  funext _ x
  cases x <;> rfl

theorem Tm.sub_ids (t : Tm Γ A) : t.sub .ids = t := by
  induction t <;> simp only [sub, Sub.ids_up, *] <;> rfl

theorem Tm.wk_cons (t : Tm Γ A) (u : Tm Δ B) (σ : Sub Γ Δ) :
    t.wk.sub (Sub.cons u σ) = t.sub σ := by
  rw [wk, ren_sub]
  rfl

theorem dropBinder : Drop := by
  intro Γ A B t u
  rw [Tm.fill, Tm.wk_cons, Tm.sub_ids]

theorem Tm.fill_up (t : Tm (B :: Γ) A) (σ : Sub Γ Δ) (u : Tm Δ B) :
    (t.sub (σ.up B)).fill u = t.sub (Sub.cons u σ) := by
  rw [fill, sub_sub]
  congr 1
  funext _ x
  cases x with
  | vz => rfl
  | vs y => exact dropBinder (σ y) u

end P15
