import P15.Guard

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

end P15.SyntaxRel

namespace P15.LongForms
open Tm
variable {Γ : Cx} {A B : Ty}

theorem ite_congr (p : Tm Γ two) {s s' t t' : Tm Γ A} (e : BetaEta s s') (d : BetaEta t t') :
    BetaEta (iteTm p s t) (iteTm p s' t') := splitCongr e.wk d.wk

/-- Push an arbitrary one-input observation through a Boolean test. -/
theorem observe (f : Tm (A :: Γ) B) (p : Tm Γ two) (s t : Tm Γ A) :
    BetaEta (f.fill (iteTm p s t)) (iteTm p (f.fill s) (f.fill t)) :=
  (Conv.appβ f _).symm.trans ((moveCaseArg p f.lam s t).symm.trans
    (ite_congr _ (.appβ _ _) (.appβ _ _)))

end P15.LongForms
