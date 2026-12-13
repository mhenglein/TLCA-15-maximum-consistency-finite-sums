import P15.Seen

/-! If a fresh predicate cannot distinguish two variable calls on a
    given path, their head variables agree there and so do the tests
    of each pair of arguments. No assumption of fresh heads is made. -/
namespace P15.Tracking
open Tm LongForms
variable {Γ Δ : Cx} {A B L : Ty} {i : Nat} {p : Tm Γ two}

def constant (b : Tm Γ L) : (A : Ty) → Tm Γ (Label L A)
  | .arr X Y => lam ((constant b Y).wk (B := X))
  | .atom _ | .zero | .one | .sum _ _ | .prod _ _ => b

theorem Args.congr (r : Args Γ i A) (σ : Sub Γ Δ) {l v : Tm Δ (Label L A)}
    (h : BetaEta l v) : BetaEta (r.read σ l) (r.read σ v) := by
  induction r with
  | done => exact h
  | more x _ j => exact j (.plug (.appL .here (x.sub σ)) h)

theorem Args.const (r : Args Γ i A) (σ : Sub Γ Δ) (b : Tm Δ L) :
    BetaEta (r.read σ (constant b A)) b := by
  induction r with
  | done => exact .refl _
  | @more X Y x r j =>
    have d := Conv.appβ (e := true) (constant b Y).wk (x.sub σ)
    rw [dropBinder] at d
    exact (r.congr _ d).trans j

def index : {Γ : Cx} → {A : Ty} → Var Γ A → Nat
  | _, _, .vz => 0
  | _, _, .vs x => index x + 1

theorem index_inj (x : Var Γ A) (y : Var Γ B) (e : index x = index y) :
    ∃ h : A = B, h ▸ x = y := by
  induction x generalizing B with
  | vz => cases y with
    | vz => exact ⟨rfl,rfl⟩
    | vs z => exact False.elim (Nat.succ_ne_zero (index z) e.symm)
  | vs x j => cases y with
    | vz => exact False.elim (Nat.succ_ne_zero (index x) e)
    | vs y =>
      obtain ⟨rfl,rfl⟩ := j y (Nat.succ.inj e)
      exact ⟨rfl,rfl⟩

theorem atVar (x : Var Γ A) (l : Tm Δ (Label two A)) :
    ∃ k : Palette two Γ Δ, k x = l := by
  induction x with
  | @vz X Γ =>
    let k : Palette two (X :: Γ) Δ
      | _, .vz => l
      | Y, .vs _ => constant yes Y
    exact ⟨k,rfl⟩
  | @vs Γ X Y x j =>
    obtain ⟨k,rfl⟩ := j l
    let m : Palette two (Y :: Γ) Δ
      | _, .vz => constant yes _
      | _, .vs y => k y
    exact ⟨m,rfl⟩

def Reads (p : Tm Γ two) (a b : Args Γ i A) : Prop :=
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (l : Tm Δ (Label two A)), Along (p.sub σ) (a.read σ l) (b.read σ l)

theorem Seen.head (a : Args Γ i A) (b : Args Γ i B) (f : Var Γ A) (g : Var Γ B)
    (h : Seen p (a.call (var f)) (b.call (var g))) (d : index f ≠ index g) :
    Along p yes no := by
  let k : Palette two Γ Γ := fun X v =>
    constant (if index v = index f then yes else no) X
  have u := h.compare a b f g .ids k
  have e : k f = constant yes A := by simp [k]
  have w : k g = constant no B := by simp [k,Ne.symm d]
  rw [sub_ids,e,w] at u
  exact (Along.of (a.const _ _).symm).trans (u.trans (.of (b.const _ _)))

theorem Seen.reads (a b : Args Γ i A) (f : Var Γ A)
    (h : Seen p (a.call (var f)) (b.call (var f))) : Reads p a b := by
  intro Δ σ l
  obtain ⟨k,rfl⟩ := atVar f l
  exact h.compare a b f f σ k

variable {a b : Args Γ i B} {x y : Tm Γ A}

theorem Reads.tail (h : Reads p (.more x a) (.more y b)) : Reads p a b := by
  intro Δ σ l
  have d := h σ (lam l.wk)
  have step (r : Args Γ i B) (u : Tm Γ A) :
      BetaEta ((Args.more u r).read σ (lam l.wk)) (r.read σ l) := by
    have k := Conv.appβ (e := true) l.wk (u.sub σ)
    rw [dropBinder] at k
    exact r.congr σ k
  exact (Along.of (step a x).symm).trans (d.trans (.of (step b y)))

theorem Reads.input (h : Reads p (.more x a) (.more y b)) : Seen p x y := by
  intro Δ σ k
  let m := lam (constant (app k.wk (var .vz : Tm (A :: Δ) _)) B)
  have d := h σ m
  have step (r : Args Γ i B) (u : Tm Γ A) :
      BetaEta ((Args.more u r).read σ m) (app k (u.sub σ)) := by
    have v := Conv.appβ (e := true) (constant (app k.wk (var .vz)) B) (u.sub σ)
    have nat {Ξ Ω : Cx} (f : Tm Ξ two) (τ : Sub Ξ Ω) (T : Ty) :
        (constant f T).sub τ = constant (f.sub τ) T := by
      induction T with
      | arr _ _ _ j => simp only [constant,sub,j,wk_sub] <;> rfl
      | atom | zero | one | prod | sum => rfl
    simp only [fill,nat,sub,wk_cons,sub_ids,Sub.cons] at v
    exact (r.congr σ v).trans (r.const _ _)
  exact (Along.of (step a x).symm).trans (d.trans (.of (step b y)))

end P15.Tracking
