import P15.Guard
import P15.Examples

namespace P15.Probes
open Tm Examples

abbrev Observer (A : Ty) := Ty.arr (.arr A two) two

variable {Γ : Cx} {A B : Ty}
def oneTest (f : Tm Γ (Observer A)) := app f (lam yes)
def otherTest (f : Tm Γ (Observer A)) := app f (lam no)
def passes (f : Tm Γ (Observer A)) := hit (oneTest f) (otherTest f)

/-- In a context with a Y, X is impossible. The first probe cannot pass. -/
theorem firstFails (c : Tm Γ (.arr A (.arr B .zero))) (f : Tm Γ (Observer A)) :
    BetaEta ((passes f).wk (B := B)) no := by
  have z : Tm (A :: B :: Γ) .zero :=
    app (app c.wk.wk (var .vz)) (var (.vs .vz))
  have k : BetaEta (oneTest (f.wk (B := B))) (otherTest f.wk) :=
    (theory true).applyBoth (.refl f.wk) (lamCongr (.zeroη rfl z yes no))
  unfold passes hit
  rw [ite_wk, ite_wk]
  exact hit_same _ _ k

/-- No assumed equation and no appeal to finite completeness. -/
theorem incompatible (c : Tm Γ (.arr A (.arr B .zero)))
    (f : Tm Γ (Observer A)) (g : Tm Γ (Observer B)) :
    BetaEta (iteTm (passes f) (passes g) no) no := by
  apply gated_hit (passes f) (oneTest g) (otherTest g)
  exact (moveCaseArg _ g _ _).trans
    ((theory true).applyBoth (.refl g) (maskedFunction _ _ _ (firstFails c f)))

/-- A flat table with four binary observations and sixteen leaves.
    true is the left tag. Each input is tested on every path. -/
abbrev Table4 := Bool → Bool → Bool → Bool → Bool

def leaf (b : Bool) : Tm Γ two := if b then yes else no

def tree (a b c d : Tm Γ two) (r : Table4) : Tm Γ two :=
  let fourth i j k := iteTm d (leaf (r i j k true)) (leaf (r i j k false))
  let third i j := iteTm c (fourth i j true) (fourth i j false)
  let second i := iteTm b (third i true) (third i false)
  iteTm a (second true) (second false)

def special : Table4 := fun i j k l => i && !j && k && !l
def blank : Table4 := fun _ _ _ _ => false

theorem differentLeaves : special true false true false ≠ blank true false true false := by decide

theorem tree_sub {Δ : Cx} (a b c d : Tm Γ two) (r : Table4) (σ : Sub Γ Δ) :
    (tree a b c d r).sub σ = tree (a.sub σ) (b.sub σ) (c.sub σ) (d.sub σ) r := by
  simp only [tree, ite_sub]
  have h (i : Bool) : (leaf i).sub σ = leaf i := by cases i <;> rfl
  simp only [h]

abbrev Four := [two,two,two,two]
def v₁ : Tm Four two := var .vz
def v₂ : Tm Four two := var (.vs .vz)
def v₃ : Tm Four two := var (.vs (.vs .vz))
def v₄ : Tm Four two := var (.vs (.vs (.vs .vz)))

set_option maxHeartbeats 1000000 in
theorem special_eq : BetaEta (tree v₁ v₂ v₃ v₄ special) (iteTm (hit v₁ v₂) (hit v₃ v₄) no) := by
  apply ground_complete (by simp [GroundCtx, Four, two, Ty.ground]) (by exact ⟨trivial,trivial⟩)
  intro g
  simp only [tree, hit, iteTm, eval, eval_wk, v₁, v₂, v₃, v₄]
  cases g .vz <;> cases g (.vs .vz) <;> cases g (.vs (.vs .vz)) <;>
    cases g (.vs (.vs (.vs .vz))) <;> rfl

theorem blank_eq : BetaEta (tree v₁ v₂ v₃ v₄ blank) no := by
  apply ground_complete (by simp [GroundCtx, Four, two, Ty.ground]) (by exact ⟨trivial,trivial⟩)
  intro g
  simp only [tree, iteTm, eval, eval_wk, v₁, v₂, v₃, v₄]
  cases g .vz <;> cases g (.vs .vz) <;> cases g (.vs (.vs .vz)) <;>
    cases g (.vs (.vs (.vs .vz))) <;> rfl

def observed (f : Tm Γ (Observer A)) (g : Tm Γ (Observer B)) (r : Table4) :=
  tree (oneTest f) (otherTest f) (oneTest g) (otherTest g) r

theorem trees_equal (c : Tm Γ (.arr A (.arr B .zero)))
    (f : Tm Γ (Observer A)) (g : Tm Γ (Observer B)) :
    BetaEta (observed f g special) (observed f g blank) := by
  let σ : Sub Four Γ := .cons (oneTest f) (.cons (otherTest f)
    (.cons (oneTest g) (.cons (otherTest g) .nil)))
  have a := betaEta_sub special_eq σ
  have b := betaEta_sub blank_eq σ
  rw [tree_sub, ite_sub, hit_sub, hit_sub] at a
  rw [tree_sub] at b
  exact a.trans ((incompatible c f g).trans b.symm)

abbrev Root := [Observer X, Observer Y, Ty.arr X (.arr Y .zero), Ty.one]
def f₀ : Tm Root (Observer X) := var .vz
def g₀ : Tm Root (Observer Y) := var (.vs .vz)
def c₀ : Tm Root (.arr X (.arr Y .zero)) := var (.vs (.vs .vz))
def program (r : Table4) := observed f₀ g₀ r

theorem same_program : BetaEta (program special) (program blank) :=
  trees_equal c₀ f₀ g₀

theorem same_observations : Contextual (program special) (program blank) :=
  candidate_contextual (candidate true) same_program

/-- Direct semantic check, independent of the syntactic equality proof. -/
theorem unreachable {U V : Type} (c : U → V → Empty)
    (f : (U → Bool) → Bool) (g : (V → Bool) → Bool)
    (x : f (fun _ => true) ≠ f (fun _ => false))
    (y : g (fun _ => true) ≠ g (fun _ => false)) : False := by
  apply x
  apply congrArg f
  funext u
  exact False.elim (y (congrArg g (funext fun v => Empty.elim (c u v))))

end P15.Probes
