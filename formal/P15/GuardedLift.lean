import P15.LocalRetract

/-! On a killed domain all conditional equations hold. This lets us
    use a default for an entire arrow or sum when a component has no point. -/
namespace P15.SyntaxRel
open Tm Guarded
variable {Ω Γ Δ Θ : Cx} {c : Tm Ω two} {A B X : Ty} {M : Assignment} {R : Family M}

def ignoredDomain (h : Kills c A) (u : Tm Γ (.arr A B))
    (v : Tm Γ ((Ty.arr A B).inst M)) : Lift c Γ (values c R (.arr A B)) where
  enc := v.wk
  dec := u.wk
  up := by
    intro Δ σ f
    apply Close.of
    intro Θ ρ
    simp only [values]
    intro Ξ τ x y _
    exact .dead h x
  down := by
    intro Δ σ f g _
    apply EqAt.ext
    exact .dead h (var .vz)

structure Side (c : Tm Ω two) (R : Family M) (Γ : Cx) (i : Op A X) where
  put : Tm (A :: Γ) (X.inst M)
  get : Tm (A.inst M :: Γ) X
  up : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A), Related c R X (i.act x) (run put σ x)
  down : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A) (y : Tm Δ (A.inst M)),
    Related c R A x y → EqAt c (i.act x) (run get σ y)

def Side.ignored (i : Op A X) (h : Kills c A) (u : Tm Γ X) (v : Tm Γ (X.inst M)) :
    Side c R Γ i :=
  ⟨v.wk,u.wk,fun _ _ x => .dead h x,fun _ _ x _ _ => .dead h x⟩

def Side.left (a : Lift c Γ (values c R A)) (B : Ty) :
    Side c R Γ (inLeft A B) where
  put := .left a.enc
  get := .left a.dec
  up := fun _ σ x => related_left (a.up σ x)
  down := fun _ σ _ _ d => (a.recover σ d).inl

def Side.right (A : Ty) (a : Lift c Γ (values c R B)) :
    Side c R Γ (inRight A B) where
  put := .right a.enc
  get := .right a.dec
  up := fun _ σ x => related_right (a.up σ x)
  down := fun _ σ _ _ d => (a.recover σ d).inr

theorem cases_left (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) X) (σ : Sub Γ Δ)
    (x : Tm Δ A) : BetaEta (run (casesMap l r) σ (left x)) (run l σ x) := by
  simp only [run,casesMap,sub,sub_sub,Sub.up_comp,Sub.cons]
  refine (Conv.leftβ _ _ _).trans ?_
  rw [fill_up]
  exact .refl _

theorem cases_right (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) X) (σ : Sub Γ Δ)
    (x : Tm Δ B) : BetaEta (run (casesMap l r) σ (right x)) (run r σ x) := by
  simp only [run,casesMap,sub,sub_sub,Sub.up_comp,Sub.cons]
  refine (Conv.rightβ _ _ _).trans ?_
  rw [fill_up]
  exact .refl _

def bySides (l : Side c R Γ (inLeft A B)) (r : Side c R Γ (inRight A B)) :
    Lift c Γ (values c R (.sum A B)) where
  enc := casesMap l.put r.put
  dec := casesMap l.get r.get
  up := by
    intro Δ σ x
    refine sum_up _ ?_ ?_ σ x
    · intro Θ ρ a
      exact (l.up ρ a).change (.refl _) (cases_left _ _ _ _)
    · intro Θ ρ b
      exact (r.up ρ b).change (.refl _) (cases_right _ _ _ _)
  down := by
    intro Δ σ x y h
    cases h with
    | left d => exact (l.down σ _ _ d).trans (.of (cases_left _ _ _ _).symm)
    | right d => exact (r.down σ _ _ d).trans (.of (cases_right _ _ _ _).symm)

end P15.SyntaxRel
