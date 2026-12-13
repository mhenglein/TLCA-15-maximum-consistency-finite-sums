import P15.Density

/-!
Syntactic logical relations. An observation on two possibly different
types has the same answer type on each side. Closing a relation under all
its observations lets us handle neutral sums without choosing a tag.
-/
namespace P15.SyntaxRel
open Tm
variable {Γ Δ Θ Ξ : Cx} {A B C X Y Z : Ty}

abbrev Pairing (A B : Ty) := ∀ ⦃Γ⦄, Tm Γ A → Tm Γ B → Prop

def run (l : Tm (A :: Γ) C) (σ : Sub Γ Δ) (a : Tm Δ A) : Tm Δ C :=
  l.sub (.cons a σ)

theorem run_sub (l : Tm (A :: Γ) C) (σ : Sub Γ Δ) (a : Tm Δ A) (τ : Sub Δ Θ) :
    (run l σ a).sub τ = run l (σ.comp τ) (a.sub τ) := by
  unfold run
  rw [sub_sub]
  congr 1
  funext _ x
  cases x <;> rfl

theorem run_under (l : Tm (A :: Γ) C) (σ : Sub Γ Δ) (τ : Sub Δ Θ) (a : Tm Θ A) :
    run (l.sub (σ.up A)) τ a = run l (σ.comp τ) a := by
  unfold run
  rw [sub_sub]
  congr 1
  funext _ x
  cases x with
  | vz => rfl
  | vs v => exact wk_cons (σ v) a τ

theorem run_var (l : Tm (A :: Γ) C) :
    run l .shift (var .vz : Tm (A :: Γ) A) = l := l.via_var

theorem run_via (l : Tm (Y :: Δ) C) (f : Tm (X :: Γ) Y) (σ : Sub Γ Δ)
    (τ : Sub Δ Θ) (x : Tm Θ X) :
    run (l.via (f.sub (σ.up _))) τ x = run l τ (run f (σ.comp τ) x) := by
  rw [← run_under]
  unfold via run
  rw [sub_sub]
  congr 1
  funext _ w
  cases w <;> rfl

variable {P : Pairing A B} {Q : Pairing X Y}

def Tests (P : Pairing A B) (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C) : Prop :=
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A) (y : Tm Δ B), P x y →
    BetaEta (run l σ x) (run r σ y)

def Close (P : Pairing A B) : Pairing A B := fun {Γ} x y =>
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ) ⦃C⦄ (l : Tm (A :: Δ) C) (r : Tm (B :: Δ) C),
    Tests P l r → BetaEta (l.fill (x.sub σ)) (r.fill (y.sub σ))

variable {x x' : Tm Γ A} {y y' : Tm Γ B}

theorem Close.of (p : ∀ ⦃Δ⦄ (σ : Sub Γ Δ), P (x.sub σ) (y.sub σ)) :
    Close P x y := by
  intro Δ σ C l r h
  exact h .ids _ _ (p σ)

theorem Close.sub (h : Close P x y) (σ : Sub Γ Δ) :
    Close P (x.sub σ) (y.sub σ) := by
  intro Θ τ C l r k
  rw [sub_sub,sub_sub]
  exact h _ _ _ k

theorem Close.change (h : Close P x y) (a : BetaEta x' x) (b : BetaEta y' y) :
    Close P x' y' := by
  intro Δ σ C l r k
  exact (change_input l (betaEta_sub a σ) .ids).trans
    ((h σ l r k).trans (change_input r (betaEta_sub b σ) .ids).symm)

theorem Close.absurd (z : Tm Γ .zero) : Close P x y := by
  intro Δ σ C l r _
  exact .zeroη rfl (z.sub σ) _ _

theorem Close.test (h : Close P x y) (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C)
    (k : Tests P l r) : BetaEta (l.fill x) (r.fill y) := by
  have p := h .ids _ _ k
  rw [sub_ids, sub_ids] at p
  exact p

/-- Compose with two open terms that send related values to related terms. -/
theorem Close.bind (h : Close P x y) (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y)
    (k : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (a : Tm Δ A) (b : Tm Δ B),
      P a b → Close Q (run l σ a) (run r σ b)) :
    Close Q (l.fill x) (r.fill y) := by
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
  change BetaEta (u.fill ((run l .ids x).sub σ)) (v.fill ((run r .ids y).sub σ))
  rw [run_sub,run_sub]
  exact p

end P15.SyntaxRel
