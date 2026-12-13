import P15.Substitution

namespace P15
open Tm

/-- A logical predicate for programs whose parameters are atomic. It asks for the computations
    we can actually observe. There is no condition involving eta. -/
def Good {Δ : Cx} : (A : Ty) → Tm Δ A → Prop
  | .zero, _ => False
  | .atom i, t => ∃ x : Var Δ (.atom i), Beta t (var x)
  | .one, t => Beta t star
  | .prod A B, t => Good A (fst t) ∧ Good B (snd t)
  | .sum A B, t =>
    (∃ a : Tm Δ A, Beta t (left a) ∧ Good A a) ∨
    (∃ b : Tm Δ B, Beta t (right b) ∧ Good B b)
  | .arr A B, f => ∀ x : Tm Δ A, Good A x → Good B (app f x)

variable {A B : Ty} {Γ Δ : Cx}

theorem Good.back {s t : Tm Δ A} (p : Beta s t) (g : Good A t) : Good A s := by
  induction A with
  | zero => exact g
  | atom => obtain ⟨x, hx⟩ := g; exact ⟨x, p.trans hx⟩
  | one => exact p.trans g
  | prod A B a b =>
    exact ⟨a (.plug (.fst .here) p) g.1, b (.plug (.snd .here) p) g.2⟩
  | sum A B =>
    rcases g with ⟨x, e, h⟩ | ⟨x, e, h⟩
    · exact .inl ⟨x, p.trans e, h⟩
    · exact .inr ⟨x, p.trans e, h⟩
  | arr A B _ b =>
    exact fun x hx => b (.plug (.appL .here x) p) (g x hx)

def GoodSub (σ : Sub Γ Δ) : Prop := ∀ ⦃B⦄ (x : Var Γ B), Good B (σ x)

theorem GoodSub.push {σ : Sub Γ Δ} (h : GoodSub σ) {a : Tm Δ A} (ha : Good A a) :
    GoodSub (Sub.cons a σ) := by
  intro B x
  cases x with
  | vz => exact ha
  | vs y => exact h y

theorem fundamental (t : Tm Γ A) (σ : Sub Γ Δ) (h : GoodSub σ) : Good A (t.sub σ) := by
  induction t with
  | var x => exact h x
  | star => exact Conv.refl _
  | abort _ ih => exact False.elim (ih σ h)
  | pair s t is it =>
    exact ⟨Good.back (.fstβ _ _) (is σ h), Good.back (.sndβ _ _) (it σ h)⟩
  | fst _ ih => exact (ih σ h).1
  | snd _ ih => exact (ih σ h).2
  | left t ih => exact .inl ⟨t.sub σ, .refl _, ih σ h⟩
  | right t ih => exact .inr ⟨t.sub σ, .refl _, ih σ h⟩
  | split t l r it il ir =>
    simp only [sub]
    rcases it σ h with ⟨x, e, hx⟩ | ⟨x, e, hx⟩
    · apply Good.back ((Conv.plug (.scrut .here (l.sub (σ.up _)) (r.sub (σ.up _))) e).trans
        (.leftβ x _ _))
      rw [fill_up]
      exact il _ (h.push hx)
    · apply Good.back ((Conv.plug (.scrut .here (l.sub (σ.up _)) (r.sub (σ.up _))) e).trans
        (.rightβ x _ _))
      rw [fill_up]
      exact ir _ (h.push hx)
  | lam t ih =>
    intro x hx
    apply Good.back (Conv.appβ (t.sub (σ.up _)) x)
    rw [fill_up]
    exact ih _ (h.push hx)
  | app _ _ f a => exact f σ h _ (a σ h)

theorem closedGood (t : Tm [] A) : Good A t := by
  have h := fundamental t .ids (by intro B x; cases x)
  rw [sub_ids] at h
  exact h

theorem boolCanonical : Canonical := by
  intro t
  rcases closedGood t with ⟨a, e, h⟩ | ⟨b, e, h⟩
  · exact .inl (e.trans (Conv.plug (.left .here : Hole [] .one [] two) h))
  · exact .inr (e.trans (Conv.plug (.right .here : Hole [] .one [] two) h))

theorem emptyHasNoClosedTerm (t : Tm [] .zero) : False := closedGood t

/-- The unconditional inclusion into Scherer's contextual equivalence. -/
theorem candidate_contextual {R : Rel} (h : Candidate R) : Included R Contextual :=
  bridge dropBinder boolCanonical h

end P15
