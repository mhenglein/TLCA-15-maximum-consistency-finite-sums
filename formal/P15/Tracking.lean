import P15.AtomicTarget

/-! Keep each original atomic value as the first component and attach
    a label as the second. A variable ending in an atom can compute
    its label from the original arguments, even for nested calls. -/
namespace P15.Tracking
open Tm SyntaxRel Guarded
variable {Γ Δ Θ : Cx} {A B L : Ty} {i : Nat}

def mark (L : Ty) : Assignment := fun i => .prod (.atom i) L
def first (L : Ty) : Family (mark L) := fun _ _ x y => BetaEta x y.fst
abbrev Match (L : Ty) := Related (no (Γ := [])) (first L)
abbrev Env (L : Ty) (σ : Sub Γ Δ) (τ : Sub (ctx (mark L) Γ) Δ) :=
  Together (no (Γ := [])) (first L) σ τ

def atomLift (d : Tm Γ L) (i : Nat) : Lift (no (Γ := [])) Γ (first L i) where
  enc := pair (var .vz) d.wk
  dec := fst (var .vz)
  up := by
    intro Δ σ x
    apply Close.of
    intro Θ ρ
    exact (Conv.fstβ _ _).symm
  down := fun _ _ _ _ h => .of h

def recover (d : Tm Γ L) (A : Ty) :=
  liftType (c := no (Γ := [])) (first L) Γ A (fun i _ => atomLift d i)

def Label (L : Ty) : Ty → Ty
  | .arr A B => .arr A (Label L B)
  | _ => L

def Tracks (L : Ty) : (A : Ty) → ∀ {Γ}, Tm Γ (A.inst (mark L)) → Tm Γ (Label L A) → Prop
  | .atom _, _, y, k => BetaEta y.snd k
  | .arr A B, Γ, f, k =>
      ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A) (y : Tm Δ (A.inst (mark L))),
        Match L A x y → Tracks L B (app (f.sub σ) y) (app (k.sub σ) x)
  | _, _, _, _ => True

theorem Tracks.adjust {s t : Tm Γ (A.inst (mark L))} {k l : Tm Γ (Label L A)}
    (h : Tracks L A s k) (e : BetaEta t s) (q : BetaEta l k) : Tracks L A t l := by
  induction A generalizing Γ with
  | atom => exact (Conv.plug (.snd .here) e).trans (Conv.trans h q.symm)
  | arr A B _ j =>
    intro Δ σ x y p
    exact j (h σ x y p) (.plug (.appL .here y) (betaEta_sub e σ))
      (.plug (.appL .here x) (betaEta_sub q σ))
  | zero | one | prod | sum => trivial

theorem Tracks.sub {s : Tm Γ (A.inst (mark L))} {k : Tm Γ (Label L A)}
    (h : Tracks L A s k) (σ : Sub Γ Δ) : Tracks L A (s.sub σ) (k.sub σ) := by
  cases A with
  | atom => exact betaEta_sub h σ
  | arr =>
    intro Θ ρ x y p
    erw [sub_sub,sub_sub]
    exact h _ x y p
  | zero | one | prod | sum => trivial

theorem track (d : Tm Γ L) (s : Tm Γ A) (k : Tm Γ (Label L A)) :
    ∃ t, Match L A s t ∧ Tracks L A t k := by
  induction A generalizing Γ with
  | atom i =>
    refine ⟨pair s k,Close.of ?_,Conv.sndβ _ _⟩
    intro Δ σ
    exact (Conv.fstβ _ _).symm
  | arr A B _ j =>
    let X := A.inst (mark L)
    let u := SyntaxRel.run (recover d A).dec .shift (var .vz : Tm (X :: Γ) _)
    obtain ⟨v,p,q⟩ := j (d.wk (B := X)) (app s.wk u) (app k.wk u)
    have ev {Δ : Cx} (ρ : Sub Γ Δ) (x : Tm Δ A) (y : Tm Δ X) (h : Match L A x y) :
        BetaEta x (u.sub (.cons y ρ)) := by
      unfold u
      rw [run_sub]
      exact EqAt.unconditional ((recover d A).recover ρ h)
    refine ⟨lam v,Close.of ?_,?_⟩
    · intro Δ σ
      simp only [values,sub]
      intro Θ ρ x y h
      rw [sub_sub,sub_sub,Sub.up_comp]
      have a := p.sub (.cons y (σ.comp ρ))
      rw [sub,wk_cons] at a
      apply a.change (.plug (.appR (s.sub (σ.comp ρ)) .here) (ev (σ.comp ρ) _ _ h))
      refine (Conv.appβ _ _).trans ?_
      rw [fill_up]
      exact .refl _
    · intro Δ σ x y h
      have a : Tracks L B (v.sub (.cons y σ)) ((app k.wk u).sub (.cons y σ)) := by
        -- Transport the tracking statement to the argument context.
        exact Tracks.sub q _
      erw [Tm.sub,wk_cons] at a
      apply a.adjust _ (.plug (.appR (k.sub σ) .here) (ev σ _ _ h))
      refine (Conv.appβ _ _).trans ?_
      rw [fill_up]
      exact .refl _
  | zero | one | prod | sum =>
    have p := (recover d _).up .ids s
    exact ⟨_,p,True.intro⟩

abbrev Palette (L : Ty) (Γ Δ : Cx) := ∀ ⦃A⦄, Var Γ A → Tm Δ (Label L A)

def Records (k : Palette L Γ Δ) (τ : Sub (ctx (mark L) Γ) Δ) :=
  ∀ ⦃A⦄ (v : Var Γ A), Tracks L A (τ (v.inst (mark L))) (k v)

theorem generate (d : Tm Δ L) (σ : Sub Γ Δ) (k : Palette L Γ Δ) :
    ∃ τ, Env L σ τ ∧ Records k τ := by
  induction Γ with
  | nil => exact ⟨.nil,(fun _ x => nomatch x),(fun _ x => nomatch x)⟩
  | cons A Γ ih =>
    obtain ⟨τ,u,v⟩ := ih (fun _ x => σ (.vs x)) (fun _ x => k (.vs x))
    obtain ⟨t,e,q⟩ := track d (σ .vz) (k .vz)
    refine ⟨Sub.cons t τ,?_,?_⟩
    · intro B x
      cases x with
      | vz => exact e
      | vs y => exact u y
    · intro B x
      cases x with
      | vz => exact q
      | vs y => exact v y

theorem bool {σ : Sub Γ Δ} {τ : Sub (ctx (mark L) Γ) Δ} (h : Env L σ τ)
    (b : Tm Γ two) :
    BetaEta (b.sub σ) ((b.inst (mark L)).sub τ) := by
  have d := SyntaxRel.fundamental b h
  have q := d.test (var .vz) (var .vz) (by
    intro Θ μ x y e
    cases e with
    | left =>
      exact .of (.plug (.left (C := .one) .here)
        ((Conv.oneη rfl _).trans (Conv.oneη rfl _).symm))
    | right =>
      exact .of (.plug (.right (B := .one) .here)
        ((Conv.oneη rfl _).trans (Conv.oneη rfl _).symm)))
  exact EqAt.unconditional q

/-- A finite call of a variable, ending in the indicated atom.
    Its arguments are arbitrary terms in the original context. -/
inductive Args (Γ : Cx) (i : Nat) : Ty → Type where
  | done : Args Γ i (.atom i)
  | more {A B : Ty} (a : Tm Γ A) (r : Args Γ i B) : Args Γ i (.arr A B)

def Args.call : {A : Ty} → Args Γ i A → Tm Γ A → Tm Γ (.atom i)
  | _, .done, f => f
  | _, .more x r, f => r.call (app f x)

def Args.read (σ : Sub Γ Δ) : {A : Ty} → Args Γ i A → Tm Δ (Label L A) → Tm Δ L
  | _, .done, k => k
  | _, .more x r, k => r.read σ (app k (x.sub σ))

theorem Args.record {σ : Sub Γ Δ} {τ : Sub (ctx (mark L) Γ) Δ}
    (h : Env L σ τ) (r : Args Γ i A) (f : Tm Γ A) (l : Tm Δ (Label L A))
    (m : Tracks L A ((f.inst (mark L)).sub τ) l) :
    BetaEta ((Tm.sub τ ((r.call f).inst (mark L))).snd) (r.read σ l) := by
  induction r with
  | done => exact m
  | more x r j =>
    have e := m (.ids (Γ := Δ)) _ _ (SyntaxRel.fundamental x h)
    erw [sub_ids,sub_ids] at e
    exact j (app f x) _ e

end P15.Tracking
