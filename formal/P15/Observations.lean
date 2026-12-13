import P15.GuardEq

/-! Tests now compare answers where a fixed Boolean guard is right.
    A constantly right guard gives ordinary βη. -/
namespace P15.SyntaxRel
open Tm Guarded
variable {Γ Δ Θ Ξ Ω : Cx} {A B C X Y Z : Ty} {c : Tm Ω two}
variable {P : Pairing A B} {Q : Pairing X Y}

def Tests (c : Tm Ω two) (P : Pairing A B) (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C) : Prop :=
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A) (y : Tm Δ B), P x y →
    EqAt c (run l σ x) (run r σ y)

def Close (c : Tm Ω two) (P : Pairing A B) : Pairing A B := fun {Γ} x y =>
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ) ⦃C⦄ (l : Tm (A :: Δ) C) (r : Tm (B :: Δ) C),
    Tests c P l r → EqAt c (l.fill (x.sub σ)) (r.fill (y.sub σ))

variable {x x' : Tm Γ A} {y y' : Tm Γ B}

theorem Close.of (p : ∀ ⦃Δ⦄ (σ : Sub Γ Δ), P (x.sub σ) (y.sub σ)) :
    Close c P x y := by
  intro Δ σ C l r h
  exact h .ids _ _ (p σ)

theorem Close.sub (h : Close c P x y) (σ : Sub Γ Δ) :
    Close c P (x.sub σ) (y.sub σ) := by
  intro Θ τ C l r k
  rw [sub_sub,sub_sub]
  exact h _ _ _ k

theorem Close.adjust (h : Close c P x y) (a : EqAt c x' x) (b : EqAt c y' y) :
    Close c P x' y' := by
  intro Δ σ C l r k
  exact ((a.sub σ).use l .ids).trans
    ((h σ l r k).trans ((b.sub σ).use r .ids).symm)

theorem Close.change (h : Close c P x y) (a : BetaEta x' x) (b : BetaEta y' y) :
    Close c P x' y' := h.adjust (.of a) (.of b)

theorem Close.dead {D : Ty} (p : Kills c D) (d : Tm Γ D) : Close c P x y := by
  intro Δ σ C l r _
  exact .dead p (d.sub σ)

theorem Close.absurd (z : Tm Γ .zero) : Close c P x y := by
  intro Δ σ C l r _
  exact .of (.zeroη rfl (z.sub σ) _ _)

theorem Close.test (h : Close c P x y) (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C)
    (k : Tests c P l r) : EqAt c (l.fill x) (r.fill y) := by
  have p := h .ids _ _ k
  rw [sub_ids, sub_ids] at p
  exact p

/-- Compose with two open terms that send related values to related terms. -/
theorem Close.bind (h : Close c P x y) (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y)
    (k : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (a : Tm Δ A) (b : Tm Δ B),
      P a b → Close c Q (run l σ a) (run r σ b)) :
    Close c Q (l.fill x) (r.fill y) := by
  intro Δ σ C u v e
  have p := h σ (u.via (l.sub (σ.up _))) (v.via (r.sub (σ.up _))) (by
    intro Ω τ a b d
    rw [run_via,run_via]
    have q := (k (σ.comp τ) a b d).test (u.sub (τ.up _)) (v.sub (τ.up _)) (by
      intro Ξ ρ m n j
      rw [run_under,run_under]
      exact e _ _ _ j)
    rw [fill_up,fill_up] at q
    exact q)
  rw [via_fill,via_fill,fill_up,fill_up] at p
  change EqAt c (u.fill ((run l .ids x).sub σ)) (v.fill ((run r .ids y).sub σ))
  rw [run_sub,run_sub]
  exact p

end P15.SyntaxRel
