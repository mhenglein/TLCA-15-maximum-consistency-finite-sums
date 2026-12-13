import P15.Realization

/-! Trace rules for long forms. Each call uses one row of a named
    variable. Only tests listed by that row need to run on its input. -/
namespace P15.Samples
open Tm Transfer SyntaxRel
variable {Γ P : Cx} {M : Assignment} {A B : Ty}

inductive Claim (P : Cx) (M : Assignment) (A : Ty) where
  | row (r : Row P M A)
  | test (i : Test P M A)

def Holds (e : Store P M) (A : Ty) (v : V M A) : Claim P M A → Prop
  | .row r => Serves e A r v
  | .test i => read e A v i.1 = i.2

def push (ρ : Ren Γ P) (x : Var P A) : Ren (A :: Γ) P
  | _, .vz => x
  | _, .vs y => ρ y

inductive Trace (R : Rules P M) :
    ∀ {Γ A}, Ren Γ P → Tm Γ A → Claim P M A → Prop where
  | name {Γ : Cx} {A : Ty} {ρ : Ren Γ P} (x : Var Γ A) (r : Row P M A) :
      r ∈ R (ρ x) → Trace R ρ (var x) (.row r)
  | apply {Γ : Cx} {A B : Ty} {ρ : Ren Γ P} {f : Tm Γ (.arr A B)} {x : Tm Γ A}
      {s : List (Test P M A)} {r : Row P M B} :
      Trace R ρ f (.row (s,r)) → (∀ i ∈ s, Trace R ρ x (.test i)) →
      Trace R ρ (app f x) (.row r)
  | point {Γ : Cx} {ρ : Ren Γ P} {t : Tm Γ Z} {v : V M Z} :
      Trace R ρ t (.row v) → Trace R ρ t (.test ((),v))
  | bit {Γ : Cx} {ρ : Ren Γ P} {t : Tm Γ two} {v : V M two} :
      Trace R ρ t (.row v) → Trace R ρ t (.test ((),v))
  | left {Γ : Cx} {A : Ty} {ρ : Ren Γ P} {p : Tm Γ two} {s t : Tm Γ A} {i : Test P M A} :
      Trace R ρ p (.test ((),Sum.inl ())) → Trace R ρ s (.test i) →
      Trace R ρ (iteTm p s t) (.test i)
  | right {Γ : Cx} {A : Ty} {ρ : Ren Γ P} {p : Tm Γ two} {s t : Tm Γ A} {i : Test P M A} :
      Trace R ρ p (.test ((),Sum.inr ())) → Trace R ρ t (.test i) →
      Trace R ρ (iteTm p s t) (.test i)
  | yes {Γ : Cx} {ρ : Ren Γ P} : Trace R ρ P15.yes (.test ((),Sum.inl ()))
  | no {Γ : Cx} {ρ : Ren Γ P} : Trace R ρ P15.no (.test ((),Sum.inr ()))
  | abs {Γ : Cx} {A B : Ty} {ρ : Ren Γ P} {s : Tm (A :: Γ) B} (x : Var P A)
      {xs : Tuple P B} {v : Output M B} :
      Trace R (push ρ x) s (.test (xs,v)) → Trace R ρ s.lam (.test ((x,xs),v))

def pull (e : Store P M) : {Γ : Cx} → Ren Γ P → Valuation (ctx M Γ)
  | [], _ => .nil
  | _ :: _, ρ => (pull e (fun _ x => ρ (.vs x))).push (e (ρ .vz))

theorem pull_name (e : Store P M) (ρ : Ren Γ P) (x : Var Γ A) :
    pull e ρ (x.inst M) = e (ρ x) := by
  induction x with
  | vz => rfl
  | vs _ j => exact j (fun _ y => ρ (.vs y))

theorem pull_push (e : Store P M) (ρ : Ren Γ P) (x : Var P A) :
    pull e (push ρ x) = (pull e ρ).push (e x) := rfl

theorem Trace.sound {R : Rules P M} {ρ : Ren Γ P} {s : Tm Γ A} {c : Claim P M A}
    (h : Trace R ρ s c) {e : Store P M} (g : Realizes e R) :
    Holds e A ((s.inst M).eval (pull e ρ)) c := by
  induction h with
  | @name Γ A ρ x r w =>
    change Serves e A r (pull e ρ (x.inst M))
    rw [pull_name]
    exact g _ _ w
  | @apply Γ A B ρ f x s r _ _ i j =>
    exact i ((x.inst M).eval (pull e ρ)) j
  | point _ j | bit _ j => exact j
  | yes | no => rfl
  | @left Γ A ρ p s t i _ _ a b =>
    change (p.inst M).eval (pull e ρ) = Sum.inl () at a
    rw [Probes.eval_if,a]
    exact b
  | @right Γ A ρ p s t i _ _ a b =>
    change (p.inst M).eval (pull e ρ) = Sum.inr () at a
    rw [Probes.eval_if,a]
    exact b
  | abs _ _ j => exact j

def accepts (p : Tm Γ two) :=
  ∃ (P : Cx) (M : Assignment) (_ : GroundMap M) (_ : Store P M)
    (R : Rules P M) (ρ : Ren Γ P), Valid R ∧ Trace R ρ p (.test ((),Sum.inl ()))

theorem witness {p : Tm Γ two} (h : accepts p) :
    ∃ (M : Assignment) (_ : GroundMap M) (g : Valuation (ctx M Γ)),
    (p.inst M).eval g = Sum.inl () := by
  obtain ⟨P,M,m,d,R,ρ,a,t⟩ := h
  exact ⟨M,m,pull (solve m R d) ρ,t.sound (realize m R d a)⟩

theorem not_finite {p : Tm Γ two} (h : accepts p) : ¬ FiniteEq p no := by
  intro u
  obtain ⟨M,m,g,w⟩ := witness h
  have v : Sum.inl (β := Unit) () = Sum.inr () := w.symm.trans (u M m g)
  cases v

end P15.Samples
