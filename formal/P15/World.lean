import P15.Payload

/-! Renaming into a context that satisfies the previous condition.
    A split adds the corresponding payload type in each branch. -/
namespace P15.Tracking
open Tm LongForms Guarded
variable {Γ Δ Θ : Cx} {A B C : Ty}
variable {p : Tm Γ two} {q : Tm Δ two} {r : Tm Θ two}
variable {ρ : Ren Γ Δ} {τ : Ren Δ Θ}

def Next (p : Tm Γ two) (ρ : Ren Γ Δ) (q : Tm Δ two) :=
  Below q (p.ren ρ)

abbrev rid : Ren Γ Γ := fun _ v => v
abbrev bump : Ren Γ (A :: Γ) := fun _ v => .vs v

theorem Next.refl (p : Tm Γ two) : Next p rid p := by
  unfold Next rid
  rw [ren_id]
  exact Below.le p

theorem Next.shift (p : Tm Γ two) : Next p (bump (A := A)) p.wk := Below.le _

theorem Next.chain (a : Next p ρ q) (b : Next q τ r) : Next p (ρ.comp τ) r := by
  unfold Next
  rw [← ren_ren]
  exact (Along.rename a τ).restrict b

theorem Next.up (d : Next p ρ q) (A : Ty) : Next p.wk (ρ.up A) q.wk := by
  unfold Next
  rw [wk_ren]
  exact Along.wk d

theorem Next.equation (d : Next p ρ q) {s t : Tm Γ A} (h : Along p s t) :
    Along q (s.ren ρ) (t.ren ρ) := (h.rename _).restrict d

theorem Next.seen (d : Next p ρ q) {s t : Tm Γ A} (h : Seen p s t) :
    Seen q (s.ren ρ) (t.ren ρ) := by
  unfold Next at d
  rw [as_sub] at d
  rw [as_sub,as_sub]
  exact (h.sub _).restrict d

theorem Next.none (p : Tm Γ two) (ρ : Ren Γ Δ) : Next p ρ no :=
  Along.mk (iteRight _ _ _)

theorem Next.left (d : Next p ρ q) (b : Tm Δ two) : Next p ρ (thenAt q b) :=
  Along.branchL d b

theorem Next.right (d : Next p ρ q) (b : Tm Δ two) : Next p ρ (elseAt q b) :=
  Along.branchR d b

theorem tag_ren (x : Tm Γ (.sum A B)) (ρ : Ren Γ Δ) :
    (tag x).ren ρ = tag (x.ren ρ) := rfl

theorem getL_ren (x : Tm Γ (.sum A B)) (a : Tm Γ A) (ρ : Ren Γ Δ) :
    (getL x a).ren ρ = getL (x.ren ρ) (a.ren ρ) := by simp only [getL,ren,wk_ren,Ren.up]

theorem getR_ren (x : Tm Γ (.sum A B)) (b : Tm Γ B) (ρ : Ren Γ Δ) :
    (getR x b).ren ρ = getR (x.ren ρ) (b.ren ρ) := by simp only [getR,ren,wk_ren,Ren.up]

def onL (p : Tm Γ two) (x : Tm Γ (.sum A B)) : Tm (A :: Γ) two := (thenAt p (tag x)).wk
def onR (p : Tm Γ two) (x : Tm Γ (.sum A B)) : Tm (B :: Γ) two := (elseAt p (tag x)).wk

theorem Next.onLeft (d : Next p ρ q) (x : Tm Γ (.sum A B)) :
    Next (onL p x) (ρ.up A) (onL q (x.ren ρ)) := by
  apply Next.up
  unfold Next thenAt
  rw [ite_ren]
  exact Below.meetL (Along.branchL d _) (Along.litL _ _)

theorem Next.onRight (d : Next p ρ q) (x : Tm Γ (.sum A B)) :
    Next (onR p x) (ρ.up B) (onR q (x.ren ρ)) := by
  apply Next.up
  unfold Next elseAt
  rw [ite_ren]
  exact Below.meetR (Along.branchR d _) (Along.litR _ _)

theorem nextL (p : Tm Γ two) (x : Tm Γ (.sum A B)) : Next p bump (onL p x) :=
  Along.wk (Along.branchL (Below.le _) _)

theorem nextR (p : Tm Γ two) (x : Tm Γ (.sum A B)) : Next p bump (onR p x) :=
  Along.wk (Along.branchR (Below.le _) _)

theorem selectL (p : Tm Γ two) (x : Tm Γ (.sum A B)) : Along (onL p x) (tag x.wk) yes :=
  (Along.litL p (tag x)).wk

theorem selectR (p : Tm Γ two) (x : Tm Γ (.sum A B)) : Along (onR p x) (tag x.wk) no :=
  (Along.litR p (tag x)).wk

abbrev Local := ∀ ⦃Γ : Cx⦄, Tm Γ two → ∀ ⦃A⦄, Tm Γ A → Prop

structure Laws (F : Local) : Prop where
  move : ∀ ⦃Γ Δ : Cx⦄ ⦃p : Tm Γ two⦄ ⦃ρ : Ren Γ Δ⦄ ⦃q : Tm Δ two⦄ ⦃A⦄ ⦃s : Tm Γ A⦄,
    Next p ρ q → F p s → F q (s.ren ρ)
  back : ∀ ⦃Γ : Cx⦄ ⦃p : Tm Γ two⦄ ⦃A⦄ ⦃s t : Tm Γ A⦄, Along p s t → F p t → F p s
  empty : ∀ ⦃Γ : Cx⦄ ⦃p : Tm Γ two⦄ ⦃A⦄ (s : Tm Γ A), Along p yes no → F p s
  cover : ∀ ⦃Γ : Cx⦄ ⦃p : Tm Γ two⦄ ⦃A B C⦄ (x : Tm Γ (.sum A B)) ⦃s : Tm Γ C⦄,
    F (onL p x) s.wk → F (onR p x) s.wk → F p s

end P15.Tracking
