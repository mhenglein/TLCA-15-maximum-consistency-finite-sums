import P15.Parametricity
import P15.Support

/-! Lift a syntactic retraction through a higher-order type.
    Both maps may use parameters in the ambient context. -/
namespace P15.SyntaxRel
open Tm Support
variable {Γ Δ Θ : Cx} {A B X Y C : Ty} {M : Assignment} {R : Family M}
  {P : Pairing A B}

structure Lift (Γ : Cx) (P : Pairing A B) where
  enc : Tm (A :: Γ) B
  dec : Tm (B :: Γ) A
  up : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A), Close P x (run enc σ x)
  down : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A) (y : Tm Δ B), P x y →
    BetaEta x (run dec σ y)

theorem Lift.recover (p : Lift Γ P) (σ : Sub Γ Δ) {x : Tm Δ A} {y : Tm Δ B}
    (h : Close P x y) : BetaEta x (run p.dec σ y) := by
  have k := h.test (var .vz) (p.dec.sub (σ.up _)) (by
    intro Θ τ a b d
    rw [run_under]
    exact p.down _ a b d)
  rw [fill_up] at k
  exact k

def mapProd (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y) :
    Tm (.prod A B :: Γ) (.prod X Y) :=
  pair (l.via (fst (var .vz))) (r.via (snd (var .vz)))

theorem run_prod (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y) (σ : Sub Γ Δ)
    (x : Tm Δ (.prod A B)) :
    run (mapProd l r) σ x = pair (run l σ x.fst) (run r σ x.snd) := by
  simp only [mapProd,run,via,sub,sub_sub]
  congr 2 <;> funext _ v <;> cases v <;> rfl

def liftProd (a : Lift Γ (values R A)) (b : Lift Γ (values R B)) :
    Lift Γ (values R (.prod A B)) where
  enc := mapProd a.enc b.enc
  dec := mapProd a.dec b.dec
  up := by
    intro Δ σ x
    erw [run_prod]
    exact (related_pair (a.up σ x.fst) (b.up σ x.snd)).change (.prodη rfl _) (.refl _)
  down := by
    intro Δ σ x y h
    erw [run_prod]
    exact (Conv.prodη rfl x).trans (pairCongr (a.recover σ h.1) (b.recover σ h.2))

def mapSum (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y) :
    Tm (.sum A B :: Γ) (.sum X Y) :=
  split (var .vz) (left (l.sub (Sub.shift.up _))) (right (r.sub (Sub.shift.up _)))

theorem run_sum (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y) (σ : Sub Γ Δ)
    (x : Tm Δ (.sum A B)) :
    run (mapSum l r) σ x = split x (left (l.sub (σ.up _))) (right (r.sub (σ.up _))) := by
  simp only [mapSum,run,sub,sub_sub,Sub.up_comp]
  rfl

theorem run_left (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y) (σ : Sub Γ Δ)
    (x : Tm Δ A) : BetaEta (run (mapSum l r) σ (left x)) (left (run l σ x)) := by
  rw [run_sum]
  refine (Conv.leftβ _ _ _).trans ?_
  change BetaEta (left ((l.sub (σ.up _)).fill x)) _
  rw [fill_up]
  exact .refl _

theorem run_right (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) Y) (σ : Sub Γ Δ)
    (x : Tm Δ B) : BetaEta (run (mapSum l r) σ (right x)) (right (run r σ x)) := by
  rw [run_sum]
  refine (Conv.rightβ _ _ _).trans ?_
  change BetaEta (right ((r.sub (σ.up _)).fill x)) _
  rw [fill_up]
  exact .refl _

/-- The source may be a variable of sum type. Expand the observation,
    then use the two related branches on the generic payloads. -/
theorem sum_up (a : Lift Γ (values R A)) (b : Lift Γ (values R B))
    (σ : Sub Γ Δ) (x : Tm Δ (.sum A B)) :
    Related R (.sum A B) x (run (mapSum a.enc b.enc) σ x) := by
  intro Θ τ C u v e
  erw [run_sub]
  unfold run
  erw [← fill_up, ← via_fill]
  apply betaEta_sub
  apply sum_cases
  · change BetaEta (run u .shift (left (var .vz)))
      (run (v.via _) .shift (left (var .vz)))
    erw [run_via]
    let z : Tm (A :: Θ) A := var .vz
    have h := a.up ((σ.comp τ).comp .shift) z
    exact (e .shift _ _ (Tags.left h)).trans
      (change_input v (run_left a.enc b.enc _ z).symm .shift)
  · change BetaEta (run u .shift (right (var .vz)))
      (run (v.via _) .shift (right (var .vz)))
    erw [run_via]
    let z : Tm (B :: Θ) B := var .vz
    have h := b.up ((σ.comp τ).comp .shift) z
    exact (e .shift _ _ (Tags.right h)).trans
      (change_input v (run_right a.enc b.enc _ z).symm .shift)

def liftSum (a : Lift Γ (values R A)) (b : Lift Γ (values R B)) :
    Lift Γ (values R (.sum A B)) where
  enc := mapSum a.enc b.enc
  dec := mapSum a.dec b.dec
  up := fun _ => sum_up a b
  down := by
    intro Δ σ x y h
    cases h with
    | left d =>
      refine Conv.trans ?_ (run_left a.dec b.dec σ _).symm
      exact Conv.plug (.left (C := B) .here) (a.recover σ d)
    | right d =>
      refine Conv.trans ?_ (run_right a.dec b.dec σ _).symm
      exact Conv.plug (.right (B := A) .here) (b.recover σ d)

def mapArr (l : Tm (X :: Γ) A) (r : Tm (B :: Γ) Y) :
    Tm (.arr A B :: Γ) (.arr X Y) :=
  lam (run r (Sub.shift.comp .shift) (app (var (.vs .vz))
    (run l (Sub.shift.comp .shift) (var .vz))))

theorem run_arr (l : Tm (X :: Γ) A) (r : Tm (B :: Γ) Y) (σ : Sub Γ Δ)
    (f : Tm Δ (.arr A B)) (x : Tm Δ X) :
    BetaEta (app (run (mapArr l r) σ f) x)
      (run r σ (app f (run l σ x))) := by
  unfold mapArr
  change BetaEta (app (lam ((run r _ _).sub ((Sub.cons f σ).up X))) x) _
  refine (Conv.appβ _ _).trans ?_
  rw [fill_up, run_sub, sub, run_sub]
  exact .refl _

def liftArr (a : Lift Γ (values R A)) (b : Lift Γ (values R B)) :
    Lift Γ (values R (.arr A B)) where
  enc := mapArr a.dec b.enc
  dec := mapArr a.enc b.dec
  up := by
    intro Δ σ f
    apply Close.of
    intro Θ τ
    erw [run_sub]
    simp only [values,sub_sub]
    intro Ξ ρ x y d
    erw [run_sub,sub_sub]
    let μ := (σ.comp τ).comp ρ
    have u := a.recover μ d
    have v := (theory true).applyBoth (Conv.refl (f.sub (τ.comp ρ))) u
    have k := b.up μ (app (f.sub (τ.comp ρ)) (run a.dec μ y))
    exact k.change v (run_arr a.dec b.enc μ (f.sub (τ.comp ρ)) y)
  down := by
    intro Δ σ f g h
    refine (Conv.arrη rfl f).trans (Conv.trans (lamCongr ?_) (Conv.arrη rfl _).symm)
    let μ : Sub Γ (A :: Δ) := σ.comp .shift
    let x : Tm (A :: Δ) A := var .vz
    have k := b.recover μ (h .shift _ _ (a.up μ x))
    erw [← shift_eq, ← shift_eq, run_sub]
    exact k.trans (run_arr a.enc b.dec μ (g.sub .shift) x).symm

def liftType (R : Family M) (Γ : Cx) :
    (A : Ty) → (∀ i ∈ names A, Lift Γ (R i)) → Lift Γ (values R A)
  | .atom i, h => h i List.mem_cons_self
  | .one, _ => ⟨star,star,fun _ _ _ => Close.of (fun _ _ => True.intro),
      fun _ _ x _ _ => .oneη rfl x⟩
  | .zero, _ => ⟨var .vz,var .vz,fun _ _ x => Close.absurd x,
      fun _ _ x _ _ => .zeroη rfl x _ _⟩
  | .prod A B, h =>
    liftProd (liftType R Γ A (fun i e => h i (List.mem_append_left _ e)))
      (liftType R Γ B (fun i e => h i (List.mem_append_right _ e)))
  | .sum A B, h =>
    liftSum (liftType R Γ A (fun i e => h i (List.mem_append_left _ e)))
      (liftType R Γ B (fun i e => h i (List.mem_append_right _ e)))
  | .arr A B, h =>
    liftArr (liftType R Γ A (fun i e => h i (List.mem_append_left _ e)))
      (liftType R Γ B (fun i e => h i (List.mem_append_right _ e)))

theorem promote (R : Family M) (σ : Sub Γ Δ)
    (h : ∀ i ∈ Γ.flatMap names, Lift Δ (R i)) :
    ∃ τ : Sub (ctx M Γ) Δ, Together R σ τ := by
  induction Γ with
  | nil => exact ⟨.nil,fun _ x => nomatch x⟩
  | cons A Γ ih =>
    obtain ⟨τ,p⟩ := ih (fun _ x => σ (.vs x)) (fun i e => h i (List.mem_append_right _ e))
    let a := liftType R Δ A (fun i e => h i (List.mem_append_left _ e))
    refine ⟨Sub.cons (run a.enc .ids (σ .vz)) τ,?_⟩
    intro B x
    cases x with
    | vz => exact a.up .ids _
    | vs v => exact p v

/-- Recover a substituted equation in any world carrying retractions
    for the atoms on the interface. Internal atoms require no maps. -/
theorem reflect (R : Family M) {s t : Tm Γ A} (σ : Sub Γ Δ)
    (h : ∀ i ∈ Γ.flatMap names ++ names A, Lift Δ (R i))
    (p : BetaEta (s.inst M) (t.inst M)) : BetaEta (s.sub σ) (t.sub σ) := by
  obtain ⟨τ,d⟩ := promote R σ (fun i e => h i (List.mem_append_left _ e))
  let a := liftType R Δ A (fun i e => h i (List.mem_append_right _ e))
  exact (a.recover .ids (fundamental s d)).trans
    ((change_input a.dec (betaEta_sub p τ) .ids).trans (a.recover .ids (fundamental t d)).symm)

end P15.SyntaxRel
