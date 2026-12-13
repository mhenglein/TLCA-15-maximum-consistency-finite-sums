import P15.Recorder

/-! Paths from a specified source type down to an atomic result.
    A sum selector ignores its default when reading a label. -/
namespace P15.Tracking
open Tm Guarded
variable {Γ Δ : Cx} {A B : Ty} {i : Nat} {p : Tm Γ two} {P : Local}

inductive Route (Γ : Cx) (i : Nat) : Ty → Type where
  | done : Route Γ i (.atom i)
  | arg {A B : Ty} (x : Tm Γ A) (r : Route Γ i B) : Route Γ i (.arr A B)
  | fst {A B : Ty} (r : Route Γ i A) : Route Γ i (.prod A B)
  | snd {A B : Ty} (r : Route Γ i B) : Route Γ i (.prod A B)
  | inL {A B : Ty} (x : Tm Γ A) (r : Route Γ i A) : Route Γ i (.sum A B)
  | inR {A B : Ty} (x : Tm Γ B) (r : Route Γ i B) : Route Γ i (.sum A B)

def Route.call : {A : Ty} → Route Γ i A → Tm Γ A → Tm Γ (.atom i)
  | _, .done, f => f
  | _, .arg x r, f => r.call (app f x)
  | _, .fst r, f => r.call f.fst
  | _, .snd r, f => r.call f.snd
  | _, .inL a r, f => r.call (getL f a)
  | _, .inR b r, f => r.call (getR f b)

def Route.read (σ : Sub Γ Δ) : {A : Ty} → Route Γ i A → Tm Δ (Fields A) → Tm Δ two
  | _, .done, k => k
  | _, .arg x r, k => r.read σ (app k (x.sub σ))
  | _, .fst r, k | _, .inL _ r, k => r.read σ k.fst
  | _, .snd r, k | _, .inR _ r, k => r.read σ k.snd

def Route.Valid (P : Local) (p : Tm Γ two) : {A : Ty} → Route Γ i A → Tm Γ A → Prop
  | _, .done, _ => True
  | _, .arg x r, f => P p x ∧ r.Valid P p (app f x)
  | _, .fst r, f => r.Valid P p f.fst
  | _, .snd r, f => r.Valid P p f.snd
  | _, .inL a r, f => Along p (tag f) yes ∧ r.Valid P p (getL f a)
  | _, .inR b r, f => Along p (tag f) no ∧ r.Valid P p (getR f b)

theorem Access.route {s : Tm Γ A} (h : Access P p s) (r : Route Γ i A)
    (v : r.Valid P p s) :
    ∃ (B : Ty) (f : Var Γ B) (a : Route Γ i B), a.Valid P p (var f) ∧ r.call s = a.call (var f) := by
  induction h with
  | start x => exact ⟨_,x,r,v,rfl⟩
  | fst _ j => exact j (.fst r) v
  | snd _ j => exact j (.snd r) v
  | @call _ _ _ _ _ a _ e j => exact j (.arg a r) ⟨e,v⟩
  | getL a _ e j => exact j (.inL a r) ⟨e,v⟩
  | getR b _ e j => exact j (.inR b r) ⟨e,v⟩

theorem getL_sub (x : Tm Γ (.sum A B)) (a : Tm Γ A) (σ : Sub Γ Δ) :
    (getL x a).sub σ = getL (x.sub σ) (a.sub σ) := by simp only [getL,sub,wk_sub,Sub.up]

theorem getR_sub (x : Tm Γ (.sum A B)) (a : Tm Γ B) (σ : Sub Γ Δ) :
    (getR x a).sub σ = getR (x.sub σ) (a.sub σ) := by simp only [getR,sub,wk_sub,Sub.up]

theorem getL_inst (x : Tm Γ (.sum A B)) (a : Tm Γ A) :
    (getL x a).inst M = getL (x.inst M) (a.inst M) := by
  simp only [getL,inst,inst_wk,Var.inst]

theorem getR_inst (x : Tm Γ (.sum A B)) (a : Tm Γ B) :
    (getR x a).inst M = getR (x.inst M) (a.inst M) := by
  simp only [getR,inst,inst_wk,Var.inst]

theorem Route.observe {σ : Sub Γ Δ} {τ : Sub (ctx M Γ) Δ} (h : Env two σ τ)
    (r : Route Γ i A) (f : Tm Γ A) (v : r.Valid P p f) (k : Tm Δ (Fields A))
    (d : Along (p.sub σ) ((f.inst M).sub τ) (record A (f.sub σ) k)) :
    Along (p.sub σ) ((Tm.sub τ ((r.call f).inst M)).snd) (r.read σ k) := by
  induction r with
  | done => exact (d.use (Tm.snd (var .vz))).trans (.of (.sndβ _ _))
  | arg x r j =>
    have a := SyntaxRel.fundamental x h
    exact j _ v.2 _ ((d.app (.refl _)).trans (.of (record_app _ _ _ _ a)))
  | fst r j =>
    refine j _ v k.fst ?_
    exact (d.use (Tm.fst (var .vz))).trans (.of (.fstβ _ _))
  | snd r j =>
    refine j _ v k.snd ?_
    exact (d.use (Tm.snd (var .vz))).trans (.of (.sndβ _ _))
  | @inL A B a r j =>
    refine j _ v.2 k.fst ?_
    erw [getL_inst,getL_sub,getL_sub]
    have l : Along (p.sub σ) (tag (f.sub σ)) yes := v.1.sub σ
    have g := d.trans (((l.asLeft (a.sub σ)).symm.recording (.refl k)).trans
      (.of (record_inl _ _)))
    exact (g.getLeft ((a.inst M).sub τ)).trans (.of (.leftβ _ _ _))
  | @inR A B b r j =>
    refine j _ v.2 k.snd ?_
    erw [getR_inst,getR_sub,getR_sub]
    have l : Along (p.sub σ) (tag (f.sub σ)) no := v.1.sub σ
    have g := d.trans (((l.asRight (b.sub σ)).symm.recording (.refl k)).trans
      (.of (record_inr _ _)))
    exact (g.getRight ((b.inst M).sub τ)).trans (.of (.rightβ _ _ _))

abbrev Choices (Γ Δ : Cx) := ∀ ⦃A⦄, Var Γ A → Tm Δ (Fields A)

theorem recording_env (σ : Sub Γ Δ) (k : Choices Γ Δ) :
    ∃ τ : Sub (ctx M Γ) Δ, ∀ ⦃A⦄ (x : Var Γ A), τ (x.inst M) = record _ (σ x) (k x) := by
  induction Γ with
  | nil => exact ⟨.nil,fun _ x => nomatch x⟩
  | cons A Γ j =>
    obtain ⟨τ,h⟩ := j (fun _ v => σ (.vs v)) (fun _ v => k (.vs v))
    refine ⟨.cons (record A (σ .vz) (k .vz)) τ,?_⟩
    intro B v
    cases v with
    | vz => rfl
    | vs w => exact h w

theorem Seen.routes {Q : Local} (a : Route Γ i A) (b : Route Γ i B) (f : Var Γ A) (g : Var Γ B)
    (u : a.Valid P p (var f)) (v : b.Valid Q p (var g))
    (h : Seen p (a.call (var f)) (b.call (var g))) (σ : Sub Γ Δ) (k : Choices Γ Δ) :
    Along (p.sub σ) (a.read σ (k f)) (b.read σ (k g)) := by
  obtain ⟨τ,d⟩ := recording_env σ k
  have w : Env two σ τ := by
    intro X x
    rw [d]
    exact record_match _ _
  let proj := snd (var .vz : Tm (.prod (.atom i) two :: Δ) _)
  have e := h.inst M τ proj.lam
  have l := a.observe w _ u (k f) (by rw [Tm.inst,Tm.sub,d]; exact .refl _)
  have r := b.observe w _ v (k g) (by rw [Tm.inst,Tm.sub,d]; exact .refl _)
  exact l.symm.trans ((Along.of (Conv.appβ proj _).symm).trans
    ((e.guard (Tracking.bool w p)).trans ((Along.of (Conv.appβ proj _)).trans r)))

end P15.Tracking
