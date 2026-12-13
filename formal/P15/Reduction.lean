import P15.Substitution

/-! Audit the meaning of β. Start with only the five contractions in
    one-hole contexts, with reflexive, symmetric and transitive closure.
    Weakening is admissible, not a further conversion. -/
namespace P15.Reduction
open Tm

inductive Redex : Rel where
  | app (t : Tm (A :: Γ) B) (u : Tm Γ A) : Redex (.app (.lam t) u) (t.fill u)
  | fst (s : Tm Γ A) (t : Tm Γ B) : Redex (.fst (.pair s t)) s
  | snd (s : Tm Γ A) (t : Tm Γ B) : Redex (.snd (.pair s t)) t
  | left (s : Tm Γ A) (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C) :
      Redex (.split (.left s) l r) (l.fill s)
  | right (s : Tm Γ B) (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C) :
      Redex (.split (.right s) l r) (r.fill s)

inductive Plain : Rel where
  | redex {s t : Tm Γ A} : Redex s t → Plain s t
  | plug {s t : Tm Γ A} (c : Hole Γ A Δ B) : Plain s t → Plain (c.plug s) (c.plug t)
  | refl (s : Tm Γ A) : Plain s s
  | symm {s t : Tm Γ A} : Plain s t → Plain t s
  | trans {s t u : Tm Γ A} : Plain s t → Plain t u → Plain s u

variable {Γ Δ Ξ : Cx} {A B : Ty} {s t : Tm Γ A}

theorem ren_fill (t : Tm (A :: Γ) B) (u : Tm Γ A) (ρ : Ren Γ Δ) :
    (t.fill u).ren ρ = (t.ren (ρ.up A)).fill (u.ren ρ) := by
  rw [fill,fill,sub_ren,ren_sub]
  apply congrArg (fun σ => t.sub σ)
  funext _ x
  cases x <;> rfl

theorem redex_ren (h : Redex s t) (ρ : Ren Γ Δ) : Redex (s.ren ρ) (t.ren ρ) := by
  cases h with
  | app => rw [ren_fill]; exact .app _ _
  | fst => exact .fst _ _
  | snd => exact .snd _ _
  | left => rw [ren_fill]; exact .left _ _ _
  | right => rw [ren_fill]; exact .right _ _ _

theorem ren_plug (c : Hole Γ A Δ B) (ρ : Ren Δ Ξ)
    (p : ∀ {Θ : Cx} (σ : Ren Γ Θ), Plain (s.ren σ) (t.ren σ)) :
    Plain ((c.plug s).ren ρ) ((c.plug t).ren ρ) := by
  induction c generalizing Ξ with
  | here => exact p ρ
  | abort _ i => exact .plug (.abort .here) (i ρ)
  | pairL _ t i => exact .plug (.pairL .here (t.ren ρ)) (i ρ)
  | pairR t _ i => exact .plug (.pairR (t.ren ρ) .here) (i ρ)
  | fst _ i => exact .plug (.fst .here) (i ρ)
  | snd _ i => exact .plug (.snd .here) (i ρ)
  | @left _ _ C _ i => exact .plug (.left (C := C) .here) (i ρ)
  | @right _ _ B _ i => exact .plug (.right (B := B) .here) (i ρ)
  | scrut _ l r i =>
    exact .plug (.scrut .here (l.ren (ρ.up _)) (r.ren (ρ.up _))) (i ρ)
  | branchL x _ r i =>
    exact .plug (.branchL (x.ren ρ) .here (r.ren (ρ.up _))) (i (ρ.up _))
  | branchR x l _ i =>
    exact .plug (.branchR (x.ren ρ) (l.ren (ρ.up _)) .here) (i (ρ.up _))
  | lam _ i => exact .plug (.lam .here) (i (ρ.up _))
  | appL _ a i => exact .plug (.appL .here (a.ren ρ)) (i ρ)
  | appR f _ i => exact .plug (.appR (f.ren ρ) .here) (i ρ)

theorem plain_ren (h : Plain s t) (ρ : Ren Γ Δ) : Plain (s.ren ρ) (t.ren ρ) := by
  induction h generalizing Δ with
  | redex p => exact .redex (redex_ren p ρ)
  | plug c _ i => exact ren_plug c ρ i
  | refl => exact .refl _
  | symm _ i => exact (i ρ).symm
  | trans _ _ i j => exact (i ρ).trans (j ρ)

theorem beta_iff : Beta s t ↔ Plain s t := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl _
    | symm _ i => exact i.symm
    | trans _ _ i j => exact i.trans j
    | plug c _ i => exact .plug c i
    | wk _ i => exact plain_ren i (fun _ x => .vs x)
    | appβ => exact .redex (.app _ _)
    | fstβ => exact .redex (.fst _ _)
    | sndβ => exact .redex (.snd _ _)
    | leftβ => exact .redex (.left _ _ _)
    | rightβ => exact .redex (.right _ _ _)
    | arrη h | prodη h | oneη h | zeroη h | sumη h => contradiction
  · intro p
    induction p with
    | refl => exact .refl _
    | symm _ i => exact i.symm
    | trans _ _ i j => exact i.trans j
    | plug c _ i => exact .plug c i
    | redex r =>
      cases r with
      | app => exact .appβ _ _
      | fst => exact .fstβ _ _
      | snd => exact .sndβ _ _
      | left => exact .leftβ _ _ _
      | right => exact .rightβ _ _ _

end P15.Reduction
