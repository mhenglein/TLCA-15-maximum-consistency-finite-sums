import P15.Congruence

namespace P15
open Tm
variable {Γ Δ : Cx} {A B C X Y Z : Ty}

/-- Operations on terms commuting with all simultaneous substitutions. -/
structure Op (A B : Ty) where
  act : ∀ {Γ}, Tm Γ A → Tm Γ B
  natural : ∀ {Γ Δ} (x : Tm Γ A) (σ : Sub Γ Δ), (act x).sub σ = act (x.sub σ)

theorem Op.respect (f : Op A B) {s t : Tm Γ A} (h : BetaEta s t) :
    BetaEta (f.act s) (f.act t) := by
  have e := change_input (f.act (var .vz : Tm (A :: Γ) A)) h .ids
  rw [f.natural, f.natural] at e
  exact e

/-- Inclusion and projection with a beta-eta left inverse. -/
structure Retraction (X Y : Ty) where
  enc : Op X Y
  dec : Op Y X
  retract : ∀ {Γ} (x : Tm Γ X), BetaEta (dec.act (enc.act x)) x

def Sub.shift : Sub Γ (A :: Γ) := fun _ x => .var (.vs x)

def Tm.via (s : Tm (A :: Γ) B) (x : Tm (C :: Γ) A) : Tm (C :: Γ) B :=
  s.sub (Sub.cons x .shift)

theorem Tm.via_fill (s : Tm (A :: Γ) B) (x : Tm (C :: Γ) A) (u : Tm Γ C) :
    (s.via x).fill u = s.fill (x.fill u) := by
  simp only [via, fill, sub_sub]
  congr 1
  funext _ v
  cases v <;> rfl

theorem Tm.via_via (s : Tm (A :: Γ) B) (x : Tm (C :: Γ) A) (y : Tm (X :: Γ) C) :
    (s.via x).via y = s.via (x.via y) := by
  simp only [via, sub_sub]
  congr 1
  funext _ v
  cases v <;> rfl

theorem Tm.via_var (s : Tm (A :: Γ) B) : s.via (var .vz : Tm (A :: Γ) A) = s := by
  unfold via
  have e : Sub.cons (var .vz : Tm (A :: Γ) A) .shift = Sub.ids := by
    funext _ v; cases v <;> rfl
  rw [e, sub_ids]

theorem Tm.under_fill (s : Tm (A :: Γ) B) (x : Tm (C :: Γ) A) :
    (s.under C).fill x = s.via x := by
  rw [under, fill, ren_sub, via]
  congr 1
  funext _ v
  cases v <;> rfl

theorem Tm.shift_eq (s : Tm Γ A) : s.sub (Sub.shift (A := B)) = s.wk := by
  have h := s.sub_ren (Sub.ids) (fun _ x => Var.vs (B := B) x)
  rw [sub_ids] at h
  exact h.symm

theorem Tm.wk_via (s : Tm Γ A) (x : Tm (C :: Γ) B) :
    s.wk.via x = s.wk := by rw [via, wk_cons, shift_eq]

theorem sum_expand (s : Tm (.sum A B :: Γ) C) (u : Tm Γ (.sum A B)) :
    BetaEta (s.fill u) (.split u (s.via (left (var .vz))) (s.via (right (var .vz)))) := by
  have h := Conv.sumη (e := true) rfl u s
  rw [under_fill, under_fill] at h
  exact h

theorem sum_cases (s t : Tm (.sum A B :: Γ) C)
    (l : BetaEta (s.via (left (var .vz) : Tm (A :: Γ) _)) (t.via (left (var .vz))))
    (r : BetaEta (s.via (right (var .vz) : Tm (B :: Γ) _)) (t.via (right (var .vz)))) :
    BetaEta s t := by
  let u : Tm (.sum A B :: Γ) (.sum A B) := var .vz
  let σ : Sub Γ (.sum A B :: Γ) := .shift
  have expand (p : Tm (.sum A B :: Γ) C) :
      BetaEta p (split u ((p.via (left (var .vz) : Tm (A :: Γ) _)).sub (σ.up A))
        ((p.via (right (var .vz) : Tm (B :: Γ) _)).sub (σ.up B))) := by
    have h := Conv.sumη (e := true) rfl u (p.sub (σ.up _))
    rw [fill_up, under_fill, under_fill] at h
    have e (X : Ty) (v : Tm (X :: Γ) (.sum A B)) :
        (p.sub (σ.up _)).via (v.sub (σ.up _)) = (p.via v).sub (σ.up _) := by
      simp only [via, sub_sub]
      congr 1
      funext _ y
      cases y <;> rfl
    rw [← e A, ← e B]
    change BetaEta (p.via u) _ at h
    rw [show p.via u = p from p.via_var] at h
    exact h
  exact (expand s).trans ((splitCongr (betaEta_sub l _) (betaEta_sub r _)).trans (expand t).symm)

/-- Closed arguments suffice to test an equation, even with parameters Γ. -/
def Dense (A : Ty) : Prop :=
  ∀ ⦃Γ B⦄ (s t : Tm (A :: Γ) B),
    (∀ x : Tm [] A, BetaEta (s.fill (x.sub .nil)) (t.fill (x.sub .nil))) → BetaEta s t

theorem denseZero : Dense .zero := fun _ _ s t _ => .zeroη rfl (var .vz) s t

theorem denseOne : Dense .one := by
  intro Γ B s t h
  have e (p : Tm (.one :: Γ) B) : BetaEta p (p.fill star).wk := by
    have k := change_input p (Conv.oneη (e := true) rfl (var .vz : Tm (.one :: Γ) .one)) .shift
    change BetaEta (p.via (var .vz : Tm (.one :: Γ) .one)) _ at k
    rw [via_var] at k
    have eq : (p.fill star).wk = p.sub (Sub.cons (star : Tm (.one :: Γ) .one) .shift) := by
      rw [wk, fill, sub_ren]
      congr 1
      funext _ v; cases v <;> rfl
    rw [eq]
    exact k
  exact (e s).trans ((Conv.wk (h star)).trans (e t).symm)

theorem Dense.sum (a : Dense A) (b : Dense B) : Dense (.sum A B) := by
  intro Γ C s t h
  apply sum_cases
  · apply a
    intro x
    rw [via_fill, via_fill]
    exact h (.left x)
  · apply b
    intro x
    rw [via_fill, via_fill]
    exact h (.right x)

theorem Dense.ofRetraction (b : Dense B) (r : Retraction A B) : Dense A := by
  intro Γ C s t h
  let d := r.dec.act (var .vz : Tm (B :: Γ) B)
  let e := r.enc.act (var .vz : Tm (A :: Γ) A)
  have p : BetaEta (s.via d) (t.via d) := by
    apply b
    intro x
    rw [via_fill, via_fill]
    have k : d.fill (x.sub .nil) = (r.dec.act x).sub (Sub.nil (Γ := Γ)) := by
      unfold d fill
      rw [r.dec.natural, r.dec.natural x]
      rfl
    rw [k]
    exact h _
  have back (v : Tm (A :: Γ) C) : BetaEta ((v.via d).via e) v := by
    rw [via_via]
    have k : d.via e = r.dec.act e := r.dec.natural _ _
    rw [k]
    have a := change_input v (r.retract (var .vz : Tm (A :: Γ) A)) .shift
    exact a.trans (by rw [← via, via_var]; exact .refl _)
  exact (back s).symm.trans ((betaEta_sub p (Sub.cons e .shift)).trans (back t))

end P15
