import P15.Semantics
import P15.Enumeration

namespace P15
open Tm Listing

/-- All uses below that need representatives are at ground types. -/
abbrev D (A : Ty) := A.Val emptyAtoms
abbrev Valuation (Γ : Cx) := Env emptyAtoms Γ
abbrev Represents (Γ : Cx) (A : Ty) (v : D A) :=
  { t : Tm Γ A // ∀ g : Valuation Γ, t.eval g = v }

abbrev Reads {Γ : Cx} {C : Ty} {α : Type} (f : Valuation Γ → α) (k : α → Tm Γ C) :=
  { t : Tm Γ C // ∀ g : Valuation Γ, t.eval g = (k (f g)).eval g }

/-- To define functions it suffices to read arguments by finite case
    analysis. To read functions, apply them to every representable input. -/
structure Presentation (A : Ty) where
  values : Listing (D A)
  write : ∀ {Γ}, (v : D A) → Represents Γ A v
  read : ∀ {Γ C}, (x : Tm Γ A) → (k : D A → Tm Γ C) → Reads (fun g => x.eval g) k

namespace Presentation
variable {Γ : Cx} {A B C : Ty}

def zero : Presentation .zero where
  values := .empty
  write := fun v => nomatch v
  read := fun x _ => ⟨.abort x, fun g => Empty.elim (x.eval g)⟩

def one : Presentation .one where
  values := .unit
  write := fun v => ⟨.star, by intro _; cases v; rfl⟩
  read := fun x k => ⟨k (), by intro g; cases x.eval g; rfl⟩

def prod (a : Presentation A) (b : Presentation B) : Presentation (.prod A B) where
  values := a.values.prod b.values
  write := fun v => ⟨.pair (a.write v.1).val (b.write v.2).val, by
    intro g
    rw [eval, (a.write v.1).property g, (b.write v.2).property g]
    rfl⟩
  read := fun x k =>
    let yy := fun v => b.read (.snd x) (fun w => k (v, w))
    let xx := a.read (.fst x) (fun v => (yy v).val)
    ⟨xx.val, fun g => (xx.property g).trans ((yy ((fst x).eval g)).property g)⟩

def sum (a : Presentation A) (b : Presentation B) : Presentation (.sum A B) where
  values := a.values.sum b.values
  write := fun v => match v with
    | .inl x => ⟨.left (a.write x).val, fun g => congrArg Sum.inl ((a.write x).property g)⟩
    | .inr y => ⟨.right (b.write y).val, fun g => congrArg Sum.inr ((b.write y).property g)⟩
  read := fun {Γ C} x k =>
    let l := a.read (var .vz : Tm (A :: Γ) A) (fun v => (k (.inl v)).wk)
    let r := b.read (var .vz : Tm (B :: Γ) B) (fun v => (k (.inr v)).wk)
    ⟨.split x l.val r.val, by
      intro g
      dsimp only [eval]
      cases x.eval g with
      | inl v => exact (l.property (g.push v)).trans ((k (.inl v)).eval_wk g v)
      | inr v => exact (r.property (g.push v)).trans ((k (.inr v)).eval_wk g v)⟩

def readTable (a : Presentation A) (b : Presentation B) (x : Tm Γ (.arr A B)) :
    (xs : List (D A)) → (k : Table xs (D B) → Tm Γ C) →
      Reads (fun g i _ => x.eval g i) k
  | [], k => ⟨k blank, by
      intro g
      have e : blank = (fun i (_ : i ∈ ([] : List (D A))) => x.eval g i) := by
        funext i hi
        cases hi
      rw [e]⟩
  | i :: xs, k =>
    letI := a.values.eq
    let next := fun w => readTable a b x xs (fun f => k (put i w f))
    let z := b.read (app x (a.write i).val) (fun w => (next w).val)
    ⟨z.val, by
      intro g
      refine (z.property g).trans ?_
      dsimp only [eval]
      rw [(a.write i).property g]
      refine ((next (x.eval g i)).property g).trans ?_
      dsimp only
      rw [put_restrict i xs (x.eval g)]⟩

def arr (a : Presentation A) (b : Presentation B) : Presentation (.arr A B) where
  values := a.values.arr b.values
  write := fun {Γ} f =>
    let z := a.read (var .vz : Tm (A :: Γ) A) (fun v => (b.write (f v)).val)
    ⟨.lam z.val, by
      intro g
      funext v
      exact (z.property (g.push v)).trans ((b.write (f v)).property (g.push v))⟩
  read := fun x k => readTable a b x a.values.elems (fun f => k (a.values.total f))

end Presentation

def present : (A : Ty) → A.ground → Presentation A
  | .atom _, h => False.elim h
  | .zero, _ => .zero
  | .one, _ => .one
  | .prod A B, h => .prod (present A h.1) (present B h.2)
  | .sum A B, h => .sum (present A h.1) (present B h.2)
  | .arr A B, h => .arr (present A h.1) (present B h.2)

end P15
