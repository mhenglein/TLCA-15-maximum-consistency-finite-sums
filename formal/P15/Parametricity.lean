import P15.Observations

namespace P15.SyntaxRel
open Tm
variable {Ω Γ Δ Θ : Cx} {c : Tm Ω two} {A B C X Y : Ty} {M : Assignment}

abbrev Family (M : Assignment) := ∀ i, Pairing (.atom i) (M i)

inductive Tags (P : Pairing A X) (Q : Pairing B Y) :
    Pairing (.sum A B) (.sum X Y) where
  | left {Γ : Cx} {a : Tm Γ A} {b : Tm Γ X} : P a b → Tags P Q (.left a) (.left b)
  | right {Γ : Cx} {a : Tm Γ B} {b : Tm Γ Y} : Q a b → Tags P Q (.right a) (.right b)

def values (c : Tm Ω two) (R : Family M) : (A : Ty) → Pairing A (A.inst M)
  | .atom i => R i
  | .zero => fun _ _ _ => False
  | .one => fun _ _ _ => True
  | .prod A B => fun _ x y => Close c (values c R A) x.fst y.fst ∧ Close c (values c R B) x.snd y.snd
  | .sum A B => Tags (Close c (values c R A)) (Close c (values c R B))
  | .arr A B => fun {Γ} f g =>
      ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (a : Tm Δ A) (b : Tm Δ (A.inst M)),
        Close c (values c R A) a b →
        Close c (values c R B) (app (f.sub σ) a) (app (g.sub σ) b)

variable {R : Family M}

abbrev Related (c : Tm Ω two) (R : Family M) (A : Ty) := Close c (values c R A)

theorem related_pair {a : Tm Γ A} {a' : Tm Γ (A.inst M)}
    {b : Tm Γ B} {b' : Tm Γ (B.inst M)}
    (h : Related c R A a a') (k : Related c R B b b') :
    Related c R (.prod A B) (pair a b) (pair a' b') := by
  apply Close.of
  intro Δ σ
  exact ⟨(h.sub σ).change (.fstβ _ _) (.fstβ _ _), (k.sub σ).change (.sndβ _ _) (.sndβ _ _)⟩

theorem related_left {a : Tm Γ A} {b : Tm Γ (A.inst M)} (h : Related c R A a b) :
    Related c R (.sum A B) (left a) (left b) := by
  apply Close.of
  intro Δ σ
  exact Tags.left (h.sub σ)

theorem related_right {a : Tm Γ B} {b : Tm Γ (B.inst M)} (h : Related c R B a b) :
    Related c R (.sum A B) (right a) (right b) := by
  apply Close.of
  intro Δ σ
  exact Tags.right (h.sub σ)

theorem related_app {f : Tm Γ (.arr A B)} {g : Tm Γ ((Ty.arr A B).inst M)}
    {x : Tm Γ A} {y : Tm Γ (A.inst M)} (h : Related c R (.arr A B) f g)
    (k : Related c R A x y) : Related c R B (app f x) (app g y) := by
  have p := h.bind (Q := values c R B) (app (var .vz) x.wk) (app (var .vz) y.wk) (by
    intro Δ σ a b d
    simp only [run,sub,Sub.cons,wk_cons]
    have j := d (.ids (Γ := Δ)) _ _ (k.sub σ)
    erw [sub_ids,sub_ids] at j
    exact j)
  simp only [fill,sub,wk_cons,sub_ids,Sub.cons] at p
  exact p

def Together (c : Tm Ω two) (R : Family M) (σ : Sub Γ Δ) (τ : Sub (ctx M Γ) Δ) : Prop :=
  ∀ ⦃A⦄ (x : Var Γ A), Related c R A (σ x) (τ (x.inst M))

theorem Together.extend {σ : Sub Γ Δ} {τ : Sub (ctx M Γ) Δ}
    (e : Together c R σ τ) (ρ : Sub Δ Θ) {x : Tm Θ A} {y : Tm Θ (A.inst M)}
    (p : Related c R A x y) :
    Together c R (.cons x (σ.comp ρ)) (.cons y (τ.comp ρ)) := by
  intro B v
  cases v with
  | vz => exact p
  | vs u => exact (e u).sub ρ

theorem run_split {σ : Sub Γ Δ} (ρ : Sub Δ Θ) (a : Tm Θ (.sum A B))
    (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C) :
    run (split (var .vz) (l.sub ((σ.comp .shift).up _)) (r.sub ((σ.comp .shift).up _))) ρ a =
    split a (l.sub ((σ.comp ρ).up _)) (r.sub ((σ.comp ρ).up _)) := by
  simp only [run,sub,Sub.cons,sub_sub,Sub.up_comp]
  have u : (σ.comp (Sub.shift (A := .sum A B))).comp (.cons a ρ) = σ.comp ρ := by
    funext _ x
    simp only [Sub.comp,shift_eq,wk_cons]
  rw [u]

theorem fundamental (s : Tm Γ A) {σ : Sub Γ Δ} {τ : Sub (ctx M Γ) Δ}
    (e : Together c R σ τ) : Related c R A (s.sub σ) ((s.inst M).sub τ) := by
  induction s generalizing Δ with
  | var x => exact e x
  | star => exact Close.of (fun _ _ => True.intro)
  | abort z _ => exact Close.absurd (z.sub σ)
  | pair _ _ i j => exact related_pair (i e) (j e)
  | fst _ i =>
    exact (i e).bind (fst (var .vz)) (fst (var .vz)) (fun _ _ _ _ d => d.1)
  | snd _ i =>
    exact (i e).bind (snd (var .vz)) (snd (var .vz)) (fun _ _ _ _ d => d.2)
  | left _ i => exact related_left (i e)
  | right _ i => exact related_right (i e)
  | app _ _ i j => exact related_app (i e) (j e)
  | lam b i =>
    apply Close.of
    intro Θ ρ
    simp only [values,sub,inst,sub_sub,Sub.up_comp]
    intro Ξ ν a b' d
    have assoc {Ω : Cx} (δ : Sub Ω Δ) :
        (δ.comp ρ).comp ν = δ.comp (ρ.comp ν) := by
      funext _ x
      exact sub_sub _ _ _
    rw [assoc,assoc]
    have q := i (e.extend (ρ.comp ν) d)
    apply q.change
    · refine (Conv.appβ _ _).trans ?_
      rw [fill_up]
      exact .refl _
    · refine (Conv.appβ _ _).trans ?_
      rw [fill_up]
      exact .refl _
  | @split Γ A B C s l r i j k =>
    let u : Tm (.sum A B :: Δ) C := split (var .vz)
      (l.sub ((σ.comp .shift).up _)) (r.sub ((σ.comp .shift).up _))
    let v : Tm ((Ty.sum A B).inst M :: Δ) (C.inst M) := split (var .vz)
      ((l.inst M).sub ((τ.comp .shift).up _)) ((r.inst M).sub ((τ.comp .shift).up _))
    have w := (i e).bind (Q := values c R C) u v (by
      intro Θ ρ a b d
      unfold u v
      erw [run_split,run_split]
      cases d with
      | left h =>
        apply (j (e.extend ρ h)).change
        · refine (Conv.leftβ _ _ _).trans ?_
          rw [fill_up]
          exact .refl _
        · refine (Conv.leftβ _ _ _).trans ?_
          rw [fill_up]
          exact .refl _
      | right h =>
        apply (k (e.extend ρ h)).change
        · refine (Conv.rightβ _ _ _).trans ?_
          rw [fill_up]
          exact .refl _
        · refine (Conv.rightβ _ _ _).trans ?_
          rw [fill_up]
          exact .refl _)
    change Related c R C (run u .ids (s.sub σ)) (run v .ids ((s.inst M).sub τ)) at w
    unfold u v at w
    erw [run_split,run_split] at w
    have idc {Γ : Cx} (ξ : Sub Γ Δ) : ξ.comp .ids = ξ := by
      funext _ x
      exact sub_ids _
    rw [idc,idc] at w
    exact w

end P15.SyntaxRel
