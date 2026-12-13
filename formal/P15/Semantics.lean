import P15.Instantiation

namespace P15
open Tm

/-- Ordinary sets. No finiteness restriction is needed for soundness. -/
abbrev Atoms := Nat → Type
def Ty.Val (V : Atoms) : Ty → Type
  | .atom i => V i
  | .zero => Empty
  | .one => Unit
  | .prod A B => A.Val V × B.Val V
  | .sum A B => Sum (A.Val V) (B.Val V)
  | .arr A B => A.Val V → B.Val V

abbrev Env (V : Atoms) (Γ : Cx) := ∀ ⦃A⦄, Var Γ A → Ty.Val V A

variable {V : Atoms} {Γ Δ : Cx} {A B C : Ty}
def Env.nil : Env V [] := fun _ x => nomatch x
def Env.push (g : Env V Γ) (v : A.Val V) : Env V (A :: Γ)
  | _, .vz => v
  | _, .vs x => g x

def Tm.eval {Γ : Cx} {A : Ty} (g : Env V Γ) : Tm Γ A → A.Val V
  | .var x => g x
  | .star => ()
  | .abort t => Empty.elim (t.eval g)
  | .pair s t => (s.eval g, t.eval g)
  | .fst p => (p.eval g).1
  | .snd p => (p.eval g).2
  | .left t => Sum.inl (t.eval g)
  | .right t => Sum.inr (t.eval g)
  | .split t l r => Sum.elim (fun x => l.eval (g.push x)) (fun x => r.eval (g.push x)) (t.eval g)
  | .lam t => fun x => t.eval (g.push x)
  | .app f t => (f.eval g) (t.eval g)

def Ren.Realizes (ρ : Ren Γ Δ) (g : Env V Γ) (d : Env V Δ) : Prop :=
  ∀ ⦃A⦄ (x : Var Γ A), d (ρ x) = g x

theorem Ren.Realizes.push {ρ : Ren Γ Δ} {g : Env V Γ} {d : Env V Δ}
    (h : ρ.Realizes g d) (a : A.Val V) :
    (ρ.up A).Realizes (g.push a) (d.push a) := by
  intro B y
  cases y with
  | vz => rfl
  | vs x => exact h x

theorem Tm.eval_ren (t : Tm Γ A) (ρ : Ren Γ Δ) (g : Env V Γ) (d : Env V Δ)
    (h : ρ.Realizes g d) : (t.ren ρ).eval d = t.eval g := by
  induction t generalizing Δ <;> simp only [ren, eval]
  case var x => exact h x
  case app f a i j => rw [i _ _ _ h, j _ _ _ h]
  all_goals congr 1 <;> first | solve_by_elim | funext a; solve_by_elim [Ren.Realizes.push]

theorem Tm.eval_wk (t : Tm Γ A) (g : Env V Γ) (b : B.Val V) :
    t.wk.eval (g.push b) = t.eval g :=
  t.eval_ren (fun _ x => .vs x) g _ (by intro _ x; rfl)

theorem Tm.eval_under (t : Tm (B :: Γ) A) (g : Env V Γ) (b : B.Val V) (c : C.Val V) :
    (t.under C).eval ((g.push c).push b) = t.eval (g.push b) :=
  t.eval_ren _ _ _ (by intro _ x; cases x <;> rfl)

def Sub.Realizes (σ : Sub Γ Δ) (g : Env V Γ) (d : Env V Δ) : Prop :=
  ∀ ⦃A⦄ (x : Var Γ A), (σ x).eval d = g x

theorem Sub.Realizes.push {σ : Sub Γ Δ} {g : Env V Γ} {d : Env V Δ}
    (h : σ.Realizes g d) (a : A.Val V) :
    (σ.up A).Realizes (g.push a) (d.push a) := by
  intro B y
  cases y with
  | vz => rfl
  | vs x => exact ((σ x).eval_wk d a).trans (h x)

theorem Tm.eval_sub (t : Tm Γ A) (σ : Sub Γ Δ) (g : Env V Γ) (d : Env V Δ)
    (h : σ.Realizes g d) : (t.sub σ).eval d = t.eval g := by
  induction t generalizing Δ <;> simp only [sub, eval]
  case var x => exact h x
  case app f a i j => rw [i _ _ _ h, j _ _ _ h]
  all_goals congr 1 <;> first | solve_by_elim | funext a; solve_by_elim [Sub.Realizes.push]

theorem Tm.eval_fill (t : Tm (B :: Γ) A) (u : Tm Γ B) (g : Env V Γ) :
    (t.fill u).eval g = t.eval (g.push (u.eval g)) :=
  t.eval_sub (Sub.cons u .ids) _ g (by intro _ x; cases x <;> rfl)

def Agree (V : Atoms) : Rel := fun {Γ _} s t => ∀ g : Env V Γ, s.eval g = t.eval g

theorem Hole.preserve {s t : Tm Γ A} (c : Hole Γ A Δ B) (p : Agree V s t) :
    Agree V (c.plug s) (c.plug t) := by
  unfold Agree at *
  induction c <;> intro g <;> simp only [plug, eval, *] <;> rfl

theorem sound {e : Bool} {s t : Tm Γ A} (p : Conv e s t) : Agree V s t := by
  induction p with
  | refl => exact fun _ => rfl
  | symm _ ih => exact fun g => (ih g).symm
  | trans _ _ ih jh => exact fun g => (ih g).trans (jh g)
  | plug c _ ih => exact c.preserve ih
  | wk _ ih =>
    intro d
    let g : Env V _ := fun _ x => d (.vs x)
    exact (eval_ren _ _ g d (by intro _ x; rfl)).trans
      ((ih g).trans (eval_ren _ _ g d (by intro _ x; rfl)).symm)
  | appβ t u => exact fun g => (t.eval_fill u g).symm
  | fstβ | sndβ => exact fun _ => rfl
  | leftβ s l r => exact fun g => (l.eval_fill s g).symm
  | rightβ s l r => exact fun g => (r.eval_fill s g).symm
  | arrη _ f =>
    intro g
    funext a
    simp only [eval, eval_wk]; rfl
  | prodη => exact fun _ => rfl
  | oneη _ u => exact fun g => @Subsingleton.elim Unit _ (u.eval g) ()
  | zeroη _ z => exact fun g => Empty.elim (z.eval g)
  | sumη _ u t =>
    intro g
    simp only [eval, eval_fill, Env.push]
    cases u.eval g with
    | inl a => exact (t.eval_under g (Sum.inl a) a).symm
    | inr b => exact (t.eval_under g (Sum.inr b) b).symm

def emptyAtoms : Atoms := fun _ => Empty

theorem different (e : Bool) : ¬ Conv e (yes (Γ := [])) no := by
  intro h
  have impossible : Sum.inl (β := Unit) () = Sum.inr () := sound (V := emptyAtoms) h .nil
  cases impossible

theorem candidate (e : Bool) : Candidate (Conv e) where
  toTheory := theory e
  types := ambiguous e
  consistent := fun h => different e (h yes no)

end P15
