import P15.Conversion

namespace P15
variable {Γ Δ : Cx} {A B : Ty} {M : Assignment}

/-- Compatibility diagrams avoid any injectivity requirement on M. -/
def Ren.Match (M : Assignment) (ρ : Ren Γ Δ) (τ : Ren (ctx M Γ) (ctx M Δ)) : Prop :=
  ∀ ⦃A⦄ (x : Var Γ A), (ρ x).inst M = τ (x.inst M)

theorem Ren.Match.lift {ρ : Ren Γ Δ} {τ : Ren (ctx M Γ) (ctx M Δ)}
    (h : Ren.Match M ρ τ) (B : Ty) : Ren.Match M (ρ.up B) (τ.up (B.inst M)) := by
  intro A x
  cases x with
  | vz => rfl
  | vs y => exact congrArg Var.vs (h y)

theorem Tm.inst_ren (t : Tm Γ A) (ρ : Ren Γ Δ) (τ : Ren (ctx M Γ) (ctx M Δ))
    (h : Ren.Match M ρ τ) : (t.ren ρ).inst M = (t.inst M).ren τ := by
  induction t generalizing Δ <;> simp only [inst, ren]
  case var x => exact congrArg Tm.var (h x)
  all_goals congr 1 <;> solve_by_elim [Ren.Match.lift]

theorem Tm.inst_wk (t : Tm Γ A) :
    (t.wk (B := B)).inst M = (t.inst M).wk := t.inst_ren _ _ (by intro _ x; rfl)

theorem Tm.inst_under (t : Tm (A :: Γ) B) (C : Ty) :
    (t.under C).inst M = (t.inst M).under (C.inst M) :=
  t.inst_ren _ _ (by intro _ x; cases x <;> rfl)

def Sub.Match (M : Assignment) (σ : Sub Γ Δ) (τ : Sub (ctx M Γ) (ctx M Δ)) : Prop :=
  ∀ ⦃A⦄ (x : Var Γ A), (σ x).inst M = τ (x.inst M)

theorem Sub.Match.lift {σ : Sub Γ Δ} {τ : Sub (ctx M Γ) (ctx M Δ)}
    (h : Sub.Match M σ τ) (B : Ty) : Sub.Match M (σ.up B) (τ.up (B.inst M)) := by
  intro A x
  cases x with
  | vz => rfl
  | vs y =>
    simp only [Sub.up, Var.inst, Tm.inst_wk, h y]

theorem Tm.inst_sub (t : Tm Γ A) (σ : Sub Γ Δ) (τ : Sub (ctx M Γ) (ctx M Δ))
    (h : Sub.Match M σ τ) : (t.sub σ).inst M = (t.inst M).sub τ := by
  induction t generalizing Δ <;> simp only [inst, sub]
  case var x => exact h x
  all_goals congr 1 <;> solve_by_elim [Sub.Match.lift]

theorem Tm.inst_fill (t : Tm (B :: Γ) A) (u : Tm Γ B) :
    (t.fill u).inst M = (t.inst M).fill (u.inst M) :=
  t.inst_sub (Sub.cons u .ids) (Sub.cons (u.inst M) .ids) (by intro _ x; cases x <;> rfl)

def Hole.inst {Δ : Cx} {B : Ty} (M : Assignment) :
    Hole Γ A Δ B → Hole (ctx M Γ) (A.inst M) (ctx M Δ) (B.inst M)
  | .here => .here
  | .abort c => .abort (c.inst M)
  | .pairL c u => .pairL (c.inst M) (u.inst M)
  | .pairR t c => .pairR (t.inst M) (c.inst M)
  | .fst c => .fst (c.inst M)
  | .snd c => .snd (c.inst M)
  | .left c => .left (c.inst M)
  | .right c => .right (c.inst M)
  | .scrut c l r => .scrut (c.inst M) (l.inst M) (r.inst M)
  | .branchL t c r => .branchL (t.inst M) (c.inst M) (r.inst M)
  | .branchR t l c => .branchR (t.inst M) (l.inst M) (c.inst M)
  | .lam c => .lam (c.inst M)
  | .appL c u => .appL (c.inst M) (u.inst M)
  | .appR t c => .appR (t.inst M) (c.inst M)

theorem Hole.inst_plug (c : Hole Γ A Δ B) (s : Tm Γ A) :
    (c.plug s).inst M = (c.inst M).plug (s.inst M) := by
  induction c <;> simp only [plug, inst, Tm.inst, *] <;> rfl

theorem ambiguous (e : Bool) : Ambiguous (Conv e) := by
  intro M Γ A s t h
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | plug c _ ih => rw [Hole.inst_plug, Hole.inst_plug]; exact .plug _ ih
  | wk _ ih => rw [Tm.inst_wk, Tm.inst_wk]; exact .wk ih
  | appβ => rw [Tm.inst_fill]; exact .appβ _ _
  | fstβ => exact .fstβ _ _
  | sndβ => exact .sndβ _ _
  | leftβ => rw [Tm.inst_fill]; exact .leftβ _ _ _
  | rightβ => rw [Tm.inst_fill]; exact .rightβ _ _ _
  | arrη h f => simp only [Tm.inst, Tm.inst_wk, Var.inst]; exact .arrη h _
  | prodη h p => exact .prodη h _
  | oneη h u => exact .oneη h _
  | zeroη h v => exact .zeroη h (v.inst M) _ _
  | sumη h u t =>
    simp only [Tm.inst, Var.inst, Tm.inst_fill, Tm.inst_under]
    exact .sumη h _ _

theorem beta_subset (e : Bool) : Included Beta (Conv e) := by
  intro Γ A s t h
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | plug c _ ih => exact .plug c ih
  | wk _ ih => exact .wk ih
  | appβ => exact .appβ _ _
  | fstβ => exact .fstβ _ _
  | sndβ => exact .sndβ _ _
  | leftβ => exact .leftβ _ _ _
  | rightβ => exact .rightβ _ _ _
  | arrη h | prodη h | oneη h | zeroη h | sumη h => contradiction

theorem theory (e : Bool) : Theory (Conv e) where
  contains := beta_subset e
  symm := fun _ _ _ _ h => h.symm
  trans := fun _ _ _ _ _ h k => h.trans k
  plug := fun _ _ _ _ c _ _ h => h.plug c
  wk := fun _ _ _ _ _ h => h.wk

end P15
