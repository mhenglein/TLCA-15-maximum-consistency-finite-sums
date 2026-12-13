import P15.Interpretation

/-! Soundness of the full conversion relation, including the two
    contextual uniqueness rules for finite sums. -/
namespace P15.BCCC
variable (C : BCCC) (V : Nat → C.Obj) {Γ Δ : Cx} {A B D : Ty}

theorem den_left (t : Tm (.sum A B :: Γ) D) :
    C.den V ((t.under A).fill (.left (.var .vz))) =
      C.seq (C.rightMap (C.context V Γ) C.inl) (C.den V t) := by
  erw [C.den_fill,C.den_under,← C.assoc,C.pair_lift,C.id_seq]
  rfl

theorem den_right (t : Tm (.sum A B :: Γ) D) :
    C.den V ((t.under B).fill (.right (.var .vz))) =
      C.seq (C.rightMap (C.context V Γ) C.inr) (C.den V t) := by
  erw [C.den_fill,C.den_under,← C.assoc,C.pair_lift,C.id_seq]
  rfl

theorem preserve {s t : Tm Γ A} (c : Hole Γ A Δ B) (p : C.den V s = C.den V t) :
    C.den V (c.plug s) = C.den V (c.plug t) := by
  induction c <;> simp only [Hole.plug,den, *] <;> rfl

theorem sound {e : Bool} {s t : Tm Γ A} (p : Conv e s t) :
    C.den V s = C.den V t := by
  induction p with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | plug c _ i => exact C.preserve V c i
  | wk _ i => rw [C.den_wk,C.den_wk,i]
  | appβ t u =>
    rw [C.den_fill]
    have h := C.beta C.id (C.den V t) (C.den V u)
    rw [C.id_seq] at h
    exact h
  | fstβ s t => exact C.pair_fst (C.den V s) (C.den V t)
  | sndβ s t => exact C.pair_snd (C.den V s) (C.den V t)
  | leftβ s l r =>
    rw [C.den_fill]
    exact C.branch_left C.id (C.den V s) (C.den V l) (C.den V r)
  | rightβ s l r =>
    rw [C.den_fill]
    exact C.branch_right C.id (C.den V s) (C.den V l) (C.den V r)
  | arrη _ f =>
    rw [den,den,C.den_wk]
    exact (C.curry_eta (C.den V f)).symm
  | prodη _ p => exact (C.pair_eta (C.den V p)).symm
  | oneη => exact C.terminal_ext _ _
  | zeroη _ z => exact C.strict (C.den V z) _ _
  | sumη _ u t =>
    erw [C.den_fill,den,C.den_left,C.den_right,splitAt,C.branch_eta]
    rfl

end P15.BCCC
