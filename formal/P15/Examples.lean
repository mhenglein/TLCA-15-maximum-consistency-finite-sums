import P15.Ground

namespace P15.Examples
open Tm

abbrev X := Ty.atom 0
abbrev Y := Ty.atom 1
abbrev neg (A : Ty) := Ty.arr A .zero
abbrev NN := neg (neg X)

/-- Unused double-negated hypothesis, with no variable of type X. -/
abbrev Γ₀ : Cx := [NN]
def allZero : Assignment := fun _ => .zero
def allOne : Assignment := fun _ => .one

theorem noName : Var Γ₀ X → False := by
  intro x
  cases x with
  | vs v => cases v

theorem inhabited : Nonempty (Env (fun _ => Unit) Γ₀) :=
  ⟨Env.push .nil (fun k => k ())⟩

theorem consistentSource (z : Tm Γ₀ .zero) : False := by
  obtain ⟨g⟩ := inhabited
  exact Empty.elim (z.eval g)

theorem differentAtSource : ¬ BetaEta (yes (Γ := Γ₀)) no := by
  intro h
  obtain ⟨g⟩ := inhabited
  have e : Sum.inl (β := Unit) () = Sum.inr () := sound h g
  cases e

def contradiction : Tm (ctx allZero Γ₀) .zero := app (var .vz) (lam (var .vz))

theorem lostInNeutralModel :
    BetaEta (yes (Γ := ctx allZero Γ₀)) no :=
  .zeroη rfl contradiction _ _

theorem noValuation (g : Valuation (ctx allZero Γ₀)) : False :=
  Empty.elim (contradiction.eval g)

def repaired : Hole (ctx allOne Γ₀) two [] two :=
  .appL (.lam .here) (lam (app (var .vz) star))

theorem otherModelSeparates :
    Beta (repaired.plug yes) yes ∧ Beta (repaired.plug no) no :=
  ⟨.appβ yes _, .appβ no _⟩

/-- X may also have to be empty. This context has no closing valuation
    when X is inhabited. -/
abbrev Γ₁ : Cx := [neg X]

theorem needsEmpty {M : Assignment} (g : Valuation (ctx M Γ₁)) (v : D (M 0)) : False :=
  Empty.elim (g .vz v)

def emptyCloses : Hole (ctx allZero Γ₁) two [] two :=
  .appL (.lam .here) (lam (var .vz))

theorem emptySeparates :
    Beta (emptyCloses.plug yes) yes ∧ Beta (emptyCloses.plug no) no :=
  ⟨.appβ yes _, .appβ no _⟩

/-- The running open example, after setting X to 1+1. -/
def bothTags : Assignment := fun _ => two
abbrev vars : Cx := [X,X]
def first : Tm vars X := var .vz
def second : Tm vars X := var (.vs .vz)
def observation : Hole (ctx bothTags vars) (X.inst bothTags) [] two :=
  .appL (.lam (.appL (.lam .here) yes)) no

theorem worked :
    Beta (observation.plug (first.inst bothTags)) yes ∧
    Beta (observation.plug (second.inst bothTags)) no := by
  have reduce (u : Tm [two,two] two) :
      Beta (observation.plug u) ((u.fill yes).fill no) :=
    (Conv.plug (.appL (.lam .here) no) (Conv.appβ u yes)).trans (.appβ _ _)
  exact ⟨reduce (var .vz), reduce (var (.vs .vz))⟩

theorem variablesSeparated {R : Rel} (h : Candidate R) : ¬ R first second := by
  intro e
  exact different false (worked.1.symm.trans
    ((candidate_contextual h e bothTags (fun _ => ⟨trivial,trivial⟩) observation).trans worked.2))

end P15.Examples
