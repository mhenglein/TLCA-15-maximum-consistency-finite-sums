import P15.Route

/-! A chosen label can ignore every step, test the argument of one
    application, or select a particular field of a product or sum. -/
namespace P15.Tracking
open Tm Guarded
variable {Γ Δ : Cx} {A B : Ty} {i : Nat} {p : Tm Γ two}

def uniform (b : Tm Γ two) : (A : Ty) → Tm Γ (Fields A)
  | .arr X Y => lam ((uniform b Y).wk (B := X))
  | .prod X Y | .sum X Y => pair (uniform b X) (uniform b Y)
  | .atom _ | .zero | .one => b

theorem uniform_sub (b : Tm Γ two) (σ : Sub Γ Δ) (A : Ty) :
    (uniform b A).sub σ = uniform (b.sub σ) A := by
  induction A with
  | atom | one | zero => rfl
  | prod _ _ i j | sum _ _ i j => simp only [uniform,sub,i,j] <;> rfl
  | arr _ _ _ j => simp only [uniform,sub,wk_sub,j] <;> rfl

theorem Route.congr (r : Route Γ i A) (σ : Sub Γ Δ) {k l : Tm Δ (Fields A)}
    (h : BetaEta k l) : BetaEta (r.read σ k) (r.read σ l) := by
  induction r with
  | done => exact h
  | arg x _ j => exact j (.plug (.appL .here (x.sub σ)) h)
  | fst _ j | inL _ _ j => exact j (.plug (.fst .here) h)
  | snd _ j | inR _ _ j => exact j (.plug (.snd .here) h)

theorem Route.uniform (r : Route Γ i A) (σ : Sub Γ Δ) (b : Tm Δ two) :
    BetaEta (r.read σ (Tracking.uniform b A)) b := by
  induction r with
  | done => exact .refl _
  | @arg X Y x r j =>
    have d := Conv.appβ (e := true) (Tracking.uniform b Y).wk (x.sub σ)
    rw [dropBinder] at d
    exact (r.congr _ d).trans j
  | fst r j | inL _ r j => exact (r.congr _ (.fstβ _ _)).trans j
  | snd r j | inR _ r j => exact (r.congr _ (.sndβ _ _)).trans j

theorem choose_var (x : Var Γ A) (l : Tm Δ (Fields A)) : ∃ k : Choices Γ Δ, k x = l := by
  induction x with
  | @vz X Γ =>
    let k : Choices (X :: Γ) Δ
      | _, .vz => l
      | Y, .vs _ => uniform yes Y
    exact ⟨k,rfl⟩
  | @vs Γ X Y x j =>
    obtain ⟨k,rfl⟩ := j l
    let m : Choices (Y :: Γ) Δ
      | _, .vz => uniform yes _
      | _, .vs y => k y
    exact ⟨m,rfl⟩

def AgreeOn (p : Tm Γ two) (a b : Route Γ i A) : Prop :=
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (l : Tm Δ (Fields A)), Along (p.sub σ) (a.read σ l) (b.read σ l)

theorem Seen.distinct {P Q : Local} (a : Route Γ i A) (b : Route Γ i B)
    (f : Var Γ A) (g : Var Γ B) (u : a.Valid P p (var f)) (v : b.Valid Q p (var g))
    (h : Seen p (a.call (var f)) (b.call (var g))) (d : index f ≠ index g) :
    Along p yes no := by
  let k : Choices Γ Γ := fun X w =>
    uniform (if index w = index f then yes else no) X
  have t := h.routes a b f g u v .ids k
  have e : k f = uniform yes A := by simp [k]
  have w : k g = uniform no B := by simp [k,Ne.symm d]
  rw [sub_ids,e,w] at t
  exact (Along.of (a.uniform _ _).symm).trans (t.trans (.of (b.uniform _ _)))

theorem Seen.equal {P Q : Local} (a b : Route Γ i A)
    (f : Var Γ A) (u : a.Valid P p (var f)) (v : b.Valid Q p (var f))
    (h : Seen p (a.call (var f)) (b.call (var f))) : AgreeOn p a b := by
  intro Δ σ l
  obtain ⟨k,rfl⟩ := choose_var f l
  exact h.routes a b f f u v σ k

variable {a b : Route Γ i B} {x y : Tm Γ A}

theorem AgreeOn.tail (h : AgreeOn p (.arg x a) (.arg y b)) : AgreeOn p a b := by
  intro Δ σ l
  have d := h σ (lam l.wk)
  have step (r : Route Γ i B) (u : Tm Γ A) :
      BetaEta ((Route.arg u r).read σ (lam l.wk)) (r.read σ l) := by
    have k := Conv.appβ (e := true) l.wk (u.sub σ)
    rw [dropBinder] at k
    exact r.congr σ k
  exact (Along.of (step a x).symm).trans (d.trans (.of (step b y)))

theorem AgreeOn.input (h : AgreeOn p (.arg x a) (.arg y b)) : Seen p x y := by
  intro Δ σ k
  let m := lam (uniform (app k.wk (var .vz : Tm (A :: Δ) _)) B)
  have d := h σ m
  have step (r : Route Γ i B) (u : Tm Γ A) :
      BetaEta ((Route.arg u r).read σ m) (app k (u.sub σ)) := by
    have v := Conv.appβ (e := true) (uniform (app k.wk (var .vz)) B) (u.sub σ)
    simp only [fill,uniform_sub,sub,wk_cons,sub_ids,Sub.cons] at v
    exact (r.congr σ v).trans (r.uniform _ _)
  exact (Along.of (step a x).symm).trans (d.trans (.of (step b y)))

theorem fieldL (A : Ty) (h : ∀ ⦃Δ⦄ (σ : Sub Γ Δ)
    (l : Tm Δ (.prod (Fields B) (Fields A))),
    Along (p.sub σ) (a.read σ l.fst) (b.read σ l.fst)) : AgreeOn p a b := by
  intro Δ σ k
  let m := uniform (yes (Γ := Δ)) A
  have d := h σ (pair k m)
  exact (Along.of (a.congr σ (Conv.fstβ k m)).symm).trans
    (d.trans (.of (b.congr σ (Conv.fstβ k m))))

theorem fieldR (A : Ty) (h : ∀ ⦃Δ⦄ (σ : Sub Γ Δ)
    (l : Tm Δ (.prod (Fields A) (Fields B))),
    Along (p.sub σ) (a.read σ l.snd) (b.read σ l.snd)) : AgreeOn p a b := by
  intro Δ σ k
  let m := uniform (yes (Γ := Δ)) A
  have d := h σ (pair m k)
  exact (Along.of (a.congr σ (Conv.sndβ m k)).symm).trans
    (d.trans (.of (b.congr σ (Conv.sndβ m k))))

theorem field_diff (a : Route Γ i A) (b : Route Γ i B)
    (h : ∀ l : Tm Γ (.prod (Fields A) (Fields B)),
      Along (p.sub .ids) (a.read .ids l.fst) (b.read .ids l.snd)) : Along p yes no := by
  let l := uniform (yes (Γ := Γ)) A
  let r := uniform (no (Γ := Γ)) B
  have d := h (pair l r)
  rw [sub_ids] at d
  have u := (a.congr .ids (Conv.fstβ (e := true) l r)).trans (a.uniform _ _)
  have v := (b.congr .ids (Conv.sndβ (e := true) l r)).trans (b.uniform _ _)
  exact (Along.of u.symm).trans (d.trans (.of v))

end P15.Tracking
