import P15.Access

/-! A term permits cancellation when any further test with a fresh
    predicate suffices to recover equality with an arbitrary opponent. -/
namespace P15.Tracking
open Tm Guarded LongForms
variable {Γ Δ : Cx} {A B C : Ty} {i : Nat}
variable {p : Tm Γ two} {ρ : Ren Γ Δ} {q : Tm Δ two} {s t : Tm Γ A}

def Robust : Local := fun {Γ} p {A} s =>
  ∀ ⦃Δ⦄ (ρ : Ren Γ Δ) ⦃q⦄, Next p ρ q →
    ∀ t : Tm Δ A, Seen q (s.ren ρ) t → Along q (s.ren ρ) t

theorem Robust.move : Stable Robust := by
  intro Γ Δ p ρ q A s d h Θ τ r e t v
  rw [ren_ren] at v ⊢
  exact h _ (d.chain e) t v

theorem Robust.atId (h : Robust p s) (e : Seen p s t) : Along p s t := by
  have k := h rid (Next.refl _) t
  unfold rid at k
  rw [ren_id] at k
  exact k e

theorem robust : Laws Robust where
  move := Robust.move
  back := by
    intro Γ p A s t h k Δ ρ q d u e
    have w := d.equation h
    exact w.trans (k _ d _ (e.adjust w.symm (.refl u)))
  empty := by
    intro Γ p A s h Δ ρ q d u _
    exact (d.equation h).impossible _ _
  cover := by
    intro Γ p A B C x s l u Δ ρ q d t h
    apply Along.cover (x.ren ρ)
    · have k := l _ (d.onLeft x) t.wk
      rw [wk_ren] at k
      exact k ((nextL _ _).seen h)
    · have k := u _ (d.onRight x) t.wk
      rw [wk_ren] at k
      exact k ((nextR _ _).seen h)

theorem Along.pair {x y : Tm Γ B} (u : Along p s t) (v : Along p x y) :
    Along p (.pair s x) (.pair t y) := by
  have a := u.use (Tm.pair (var .vz) x.wk)
  have b := v.use (Tm.pair t.wk (var .vz))
  simp only [fill,Tm.sub,wk_cons,sub_ids,Sub.cons] at a b
  exact a.trans b

theorem Robust.prod {s : Tm Γ (.prod A B)} (a : Robust p s.fst) (b : Robust p s.snd) :
    Robust p s := by
  intro Δ ρ q d t e
  have l := a _ d t.fst (e.use (fst (var .vz)))
  have r := b _ d t.snd (e.use (snd (var .vz)))
  exact (Along.of (Conv.prodη rfl _)).trans ((l.pair r).trans (.of (Conv.prodη rfl _).symm))

theorem Seen.fn {s t : Tm Γ (.arr A B)} (h : Seen p s t) (a : Tm Γ A) :
    Seen p (app s a) (app t a) := by
  have d := h.use (app (var .vz) a.wk)
  simp only [fill,Tm.sub,wk_cons,sub_ids,Sub.cons] at d
  exact d

theorem Robust.arrow {f : Tm Γ (.arr A B)}
    (a : Robust p.wk (app f.wk (var .vz : Tm (A :: Γ) _))) : Robust p f := by
  intro Δ ρ q d t e
  have k := a _ (d.up A) (app t.wk (var .vz))
  rw [ren,wk_ren,ren,Ren.up] at k
  have u := k (((Next.shift q).seen e).fn (var .vz))
  exact (Along.of (Conv.arrη rfl _)).trans (u.abs.trans (.of (Conv.arrη rfl _).symm))

theorem Seen.getLeft {x y : Tm Γ (.sum A B)} (h : Seen p x y) (a : Tm Γ A) :
    Seen p (getL x a) (getL y a) := by
  have d := h.use (getL (var .vz) a.wk)
  simp only [fill,getL,Tm.sub,wk_sub,wk_cons,sub_ids,Sub.up,Sub.cons] at d
  exact d

theorem Seen.getRight {x y : Tm Γ (.sum A B)} (h : Seen p x y) (b : Tm Γ B) :
    Seen p (getR x b) (getR y b) := by
  have d := h.use (getR (var .vz) b.wk)
  simp only [fill,getR,Tm.sub,wk_sub,wk_cons,sub_ids,Sub.up,Sub.cons] at d
  exact d

theorem Robust.sum {x : Tm Γ (.sum A B)}
    (l : Robust (onL p x) (getL x.wk (var .vz)))
    (r : Robust (onR p x) (getR x.wk (var .vz))) : Robust p x := by
  intro Δ ρ q d y e
  have eq : Along q (tag (x.ren ρ)) (tag y) := e.visible (tag (var .vz))
  apply Along.cover (x.ren ρ)
  · have k := l _ (d.onLeft x) (getL y.wk (var .vz))
    rw [getL_ren,wk_ren,ren,Ren.up] at k
    have u := k (((nextL q (x.ren ρ)).seen e).getLeft (var .vz))
    have a := selectL q (x.ren ρ)
    have b := ((nextL _ _).equation eq).symm.trans a
    exact (a.asLeft (var .vz)).symm.trans (u.inl.trans (b.asLeft (var .vz)))
  · have k := r _ (d.onRight x) (getR y.wk (var .vz))
    rw [getR_ren,wk_ren,ren,Ren.up] at k
    have u := k (((nextR q (x.ren ρ)).seen e).getRight (var .vz))
    have a := selectR q (x.ren ρ)
    have b := ((nextR _ _).equation eq).symm.trans a
    exact (a.asRight (var .vz)).symm.trans (u.inr.trans (b.asRight (var .vz)))

def AccessComparison : Prop :=
  ∀ ⦃Γ⦄ ⦃p : Tm Γ two⦄ ⦃i⦄ ⦃s t : Tm Γ (.atom i)⦄,
    Access Robust p s → Access AnyArg p t → Seen p s t → Along p s t

theorem compare_cover (a : AccessComparison) (h : Cover p t) (e : A = .atom i)
    (u : Access Robust p s) (v : Seen p s t) : Along p s t := by
  induction h with
  | stop d => exact d.impossible _ _
  | hit d x =>
    subst e
    exact (a u x (v.adjust (.refl _) d.symm)).trans d.symm
  | sides x _ _ l r =>
    exact Along.cover x
      (l e (u.move Robust.move (nextL _ _)) ((nextL _ _).seen v))
      (r e (u.move Robust.move (nextR _ _)) ((nextR _ _).seen v))

theorem access_atom (a : AccessComparison) {s : Tm Γ (.atom i)}
    (u : Access Robust p s) : Robust p s := by
  intro Δ ρ q d t h
  exact compare_cover a (coverage q t) rfl (u.move Robust.move d) h

theorem second_pass (a : AccessComparison) (A : Ty) :
    (∀ ⦃Γ⦄ ⦃p : Tm Γ two⦄ ⦃s : Tm Γ A⦄, Computable Robust p s → Robust p s) ∧
    (∀ ⦃Γ⦄ ⦃p : Tm Γ two⦄ ⦃s : Tm Γ A⦄, Access Robust p s → Computable Robust p s) := by
  induction A with
  | atom => exact ⟨fun _ _ _ h => h,fun _ _ _ h => access_atom a h⟩
  | zero => exact ⟨fun _ _ s _ _ ρ _ _ _ _ => .of (.zeroη rfl (s.ren ρ) _ _),
      fun _ _ _ _ => True.intro⟩
  | one => exact ⟨fun _ _ _ _ _ _ _ _ _ _ =>
      .of ((Conv.oneη rfl _).trans (Conv.oneη rfl _).symm),fun _ _ _ _ => True.intro⟩
  | prod _ _ i j =>
    exact ⟨fun _ _ _ h => .prod (i.1 h.1) (j.1 h.2),
      fun _ _ _ h => ⟨i.2 h.fst,j.2 h.snd⟩⟩
  | arr A B i j =>
    constructor
    · intro Γ p s h
      apply Robust.arrow
      exact j.1 (h _ (Next.shift _) (var .vz) (i.2 (.start .vz)))
    · intro Γ p s h Δ ρ q d x z
      exact j.2 (.call (h.move Robust.move d) (i.1 z))
  | sum A B i j =>
    constructor
    · intro Γ p s h
      exact Robust.sum (i.1 (h.1 _ (nextL p s) (selectL p s) _))
        (j.1 (h.2 _ (nextR p s) (selectR p s) _))
    · intro Γ p s h
      exact ⟨fun _ _ _ d e x => i.2 (.getL x (h.move Robust.move d) e),
        fun _ _ _ d e x => j.2 (.getR x (h.move Robust.move d) e)⟩

theorem cancel_of_access (a : AccessComparison) : Cancellation := by
  intro Γ A s t h
  have k := evaluate robust s yes (fun B x => (second_pass a B).2 (.start x))
  exact (((second_pass a A).1 k).atId (Seen.fresh (.of h))).finish

end P15.Tracking
