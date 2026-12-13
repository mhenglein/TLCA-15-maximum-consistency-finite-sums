import P15.Along

/-! Agreement under a fresh Boolean predicate, restricted to the
    left branch of a test. All substitutions share that test. -/
namespace P15.Tracking
open Tm Guarded
variable {Γ Δ Θ : Cx} {A B : Ty} {i : Nat}
variable {p q : Tm Γ two} {s t u : Tm Γ A}

def Seen (p : Tm Γ two) (s t : Tm Γ A) : Prop :=
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (k : Tm Δ (.arr A two)),
    Along (p.sub σ) (app k (s.sub σ)) (app k (t.sub σ))

theorem Seen.symm (h : Seen p s t) : Seen p t s := fun _ σ k => (h σ k).symm

theorem Seen.fresh (h : Along (p.wk (B := .arr A two)) (app (var .vz) s.wk)
    (app (var .vz) t.wk)) : Seen p s t := by
  intro Δ σ k
  have d := h.sub (Sub.cons k σ)
  simp only [sub,Sub.cons,wk_cons] at d
  exact d

theorem Seen.inst (h : Seen p s t) (M : Assignment) :
    Seen (p.inst M) (s.inst M) (t.inst M) := by
  apply Seen.fresh
  have d := (h .shift (var .vz : Tm (.arr A two :: Γ) _)).inst M
  simp only [shift_eq,Tm.inst,inst_wk,Var.inst] at d
  exact d

theorem Seen.visible (h : Seen p s t) (k : Tm (A :: Γ) two) :
    Along p (k.fill s) (k.fill t) := by
  have d := h .ids k.lam
  rw [sub_ids,sub_ids,sub_ids] at d
  exact (Along.of (Conv.appβ _ _).symm).trans (d.trans (.of (.appβ _ _)))

theorem Seen.bool {u : Tm Γ two} (h : Seen p q u) : Along p q u :=
  h.visible (var .vz)

theorem Seen.change {s' t' : Tm Γ A} (h : Seen p s t) (a : BetaEta s' s)
    (b : BetaEta t' t) : Seen p s' t' := by
  intro Δ σ k
  exact (Along.of (Conv.plug (.appR k .here) (betaEta_sub a σ))).trans
    ((h σ k).trans (.of (.plug (.appR k .here) (betaEta_sub b.symm σ))))

theorem Seen.body {f g : Tm (A :: Γ) B} (h : Seen p f.lam g.lam) :
    Seen p.wk f g := by
  intro Δ σ k
  let x := σ .vz
  let τ : Sub Γ Δ := fun _ v => σ (.vs v)
  let obs : Tm (.arr A B :: Δ) two := app k.wk (app (var .vz) x.wk)
  have d := h τ obs.lam
  have a (t : Tm (A :: Γ) B) : BetaEta (app obs.lam (t.lam.sub τ)) (app k (t.sub σ)) := by
    refine (Conv.appβ _ _).trans ?_
    simp only [obs,sub,fill,wk_cons,sub_ids,Sub.cons]
    apply (theory true).applyBoth (.refl _)
    refine (Conv.appβ _ _).trans ?_
    rw [fill_up]
    unfold x τ
    rw [Sub.eta]
    exact .refl _
  have e : p.wk.sub σ = p.sub τ := by
    rw [← Sub.eta σ,wk_cons]
  rw [e]
  exact (Along.of (a f).symm).trans (d.trans (.of (a g)))

theorem Seen.left (h : Seen p (iteTm q s t) u) : Seen (iteTm q p no) s u := by
  intro Δ σ k
  have a := h σ k
  rw [ite_sub] at a ⊢
  exact ((Along.of (moveCaseArg _ _ _ _)).trans a).left

theorem Seen.right (h : Seen p (iteTm q s t) u) : Seen (iteTm q no p) t u := by
  intro Δ σ k
  have a := h σ k
  rw [ite_sub] at a ⊢
  exact ((Along.of (moveCaseArg _ _ _ _)).trans a).right

theorem Seen.both (h : Both i s t) : Seen yes s t := by
  apply Seen.fresh
  have e : Both i (app (var .vz) (s.wk (B := .arr A two))) (app (var .vz) t.wk) :=
    h.wk.apply (app (var (.vs .vz)) (var .vz))
  exact .of (boolean_atomCase _ _ i e.1 e.2)

/-- Choose labels independently for the variables. The old test p
    is unchanged by recording, even if it uses those variables. -/
theorem Seen.compare (a : Args Γ i A) (b : Args Γ i B) (f : Var Γ A) (g : Var Γ B)
    (h : Seen p (a.call (var f)) (b.call (var g)))
    (σ : Sub Γ Δ) (k : Palette two Γ Δ) :
    Along (p.sub σ) (a.read σ (k f)) (b.read σ (k g)) := by
  obtain ⟨τ,d,r⟩ := generate yes σ k
  let proj := snd (var .vz : Tm (.prod (.atom i) two :: Δ) _)
  have e := h.inst (mark two) τ proj.lam
  have l := a.record d (var f) _ (r f)
  have v := b.record d (var g) _ (r g)
  exact (Along.of ((Conv.appβ proj _).trans l).symm).trans
    ((e.guard (Tracking.bool d p)).trans (.of ((Conv.appβ proj _).trans v)))

end P15.Tracking
