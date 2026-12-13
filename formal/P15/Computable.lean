import P15.World

/-! A logical predicate relative to a chosen family of observations
    at atomic types. Sums supply actual payloads on selected paths. -/
namespace P15.Tracking
open Tm Guarded
variable {Γ Δ : Cx} {A B C : Ty} {F : Local}
variable {p : Tm Γ two} {q : Tm Δ two} {ρ : Ren Γ Δ} {s t : Tm Γ A}

def GoodAt (F : Local) : (A : Ty) → ∀ ⦃Γ⦄, Tm Γ two → Tm Γ A → Prop
  | .atom _, _, p, s => F p s
  | .one, _, _, _ | .zero, _, _, _ => True
  | .prod A B, _, p, s => GoodAt F A p s.fst ∧ GoodAt F B p s.snd
  | .arr A B, Γ, p, s =>
    ∀ ⦃Δ⦄ (ρ : Ren Γ Δ) ⦃q⦄, Next p ρ q →
      ∀ x : Tm Δ A, GoodAt F A q x → GoodAt F B q (app (s.ren ρ) x)
  | .sum A B, Γ, p, s =>
    (∀ ⦃Δ⦄ (ρ : Ren Γ Δ) ⦃q⦄, Next p ρ q →
      Along q (tag (s.ren ρ)) yes → ∀ a, GoodAt F A q (getL (s.ren ρ) a)) ∧
    (∀ ⦃Δ⦄ (ρ : Ren Γ Δ) ⦃q⦄, Next p ρ q →
      Along q (tag (s.ren ρ)) no → ∀ b, GoodAt F B q (getR (s.ren ρ) b))

abbrev Computable (F : Local) : Local := fun _ p A x => GoodAt F A p x

theorem Laws.liftMove (l : Laws F) (d : Next p ρ q) (h : Computable F p s) :
    Computable F q (s.ren ρ) := by
  unfold Computable at *
  induction A with
  | atom => exact l.move d h
  | prod _ _ i j => exact ⟨i h.1,j h.2⟩
  | zero | one => trivial
  | arr =>
    intro Θ τ r e x u
    rw [ren_ren]
    exact h _ (d.chain e) x u
  | sum =>
    constructor <;> intro Θ τ r e k <;> rw [ren_ren] at k ⊢
    · exact h.1 _ (d.chain e) k
    · exact h.2 _ (d.chain e) k

theorem Laws.liftBack (l : Laws F) (e : Along p s t) (h : Computable F p t) :
    Computable F p s := by
  unfold Computable at *
  induction A generalizing Γ with
  | atom => exact l.back e h
  | prod _ _ i j => exact ⟨i (e.use (fst (var .vz))) h.1,j (e.use (snd (var .vz))) h.2⟩
  | zero | one => trivial
  | arr A B _ j =>
    intro Δ ρ q d x u
    exact j ((d.equation e).app (.refl x)) (h ρ d x u)
  | sum A B i j =>
    constructor <;> intro Δ ρ q d k x
    · exact i ((d.equation e).getLeft x) (h.1 ρ d ((d.equation e).tag.symm.trans k) x)
    · exact j ((d.equation e).getRight x) (h.2 ρ d ((d.equation e).tag.symm.trans k) x)

theorem Laws.liftEmpty (l : Laws F) (s : Tm Γ A) (e : Along p yes no) : Computable F p s := by
  unfold Computable
  induction A generalizing Γ with
  | atom => exact l.empty s e
  | prod _ _ i j => exact ⟨i _ e,j _ e⟩
  | zero | one => trivial
  | arr _ _ _ j => exact fun _ _ _ d _ _ => j _ (d.equation e)
  | sum _ _ i j => exact ⟨fun _ _ _ d _ _ => i _ (d.equation e),
      fun _ _ _ d _ _ => j _ (d.equation e)⟩

theorem Laws.liftCover (l : Laws F) (x : Tm Γ (.sum B C))
    (a : Computable F (onL p x) s.wk) (b : Computable F (onR p x) s.wk) : Computable F p s := by
  unfold Computable at *
  induction A generalizing Γ with
  | atom => exact l.cover x a b
  | zero | one => trivial
  | prod _ _ i j => exact ⟨i _ a.1 b.1,j _ a.2 b.2⟩
  | arr A D _ j =>
    intro Δ ρ q d y k
    apply j (x.ren ρ)
    · have w := a _ (d.onLeft x) _ (l.liftMove (nextL q (x.ren ρ)) k)
      rw [wk_ren] at w
      exact w
    · have w := b _ (d.onRight x) _ (l.liftMove (nextR q (x.ren ρ)) k)
      rw [wk_ren] at w
      exact w
  | sum A D i j =>
    constructor
    · intro Δ ρ q d h y
      apply i (x.ren ρ)
      · have e := a.1 _ (d.onLeft x)
        rw [wk_ren] at e
        unfold wk
        rw [getL_ren]
        exact e ((nextL _ _).equation h) _
      · have e := b.1 _ (d.onRight x)
        rw [wk_ren] at e
        unfold wk
        rw [getL_ren]
        exact e ((nextR _ _).equation h) _
    · intro Δ ρ q d h y
      apply j (x.ren ρ)
      · have e := a.2 _ (d.onLeft x)
        rw [wk_ren] at e
        unfold wk
        rw [getR_ren]
        exact e ((nextL _ _).equation h) _
      · have e := b.2 _ (d.onRight x)
        rw [wk_ren] at e
        unfold wk
        rw [getR_ren]
        exact e ((nextR _ _).equation h) _

theorem Laws.lift (l : Laws F) : Laws (Computable F) :=
  ⟨fun _ _ _ _ _ _ _ => l.liftMove,fun _ _ _ _ _ => l.liftBack,
   fun _ _ _ => l.liftEmpty,fun _ _ _ _ _ x _ => l.liftCover x⟩

end P15.Tracking
