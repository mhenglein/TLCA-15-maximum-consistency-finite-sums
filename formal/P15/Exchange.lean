import P15.Focused

namespace P15.Focused
open Probes

/-- Erasure for the four-query fragment only. The index of the head type
    identifies f or g. Ordinary terms use de Bruijn variables. -/
def eraseQuery : Expr → Option (Tm Root two)
  | .call (.var (.arr (.up (.arr (.atom i) _)) _)) (.lam (.bind [] (.inj b .unit))) =>
    some (if i then (if b then oneTest f₀ else otherTest f₀)
      else (if b then oneTest g₀ else otherTest g₀))
  | _ => none

def eraseBody : List (Tm Root two) → Expr → Option (Tm Root two)
  | [], .bind [] (.inj b .unit) => some (leaf b)
  | q :: qs, .branch l r => do
    let a ← eraseBody qs l
    let b ← eraseBody qs r
    return iteTm q a b
  | _, _ => none

def erase : Expr → Option (Tm Root two)
  | .bind qs t => do
    let es ← qs.mapM eraseQuery
    eraseBody es t
  | _ => none

theorem erased (r : Table4) : erase (saturated r) = some (program r) := by rfl

/-- Inside the common let, two adjacent invertible matches may be
    interchanged, transposing their four children. We forget the names
    of the scrutinees. This allows every such exchange, even if a side
    condition on names would forbid one. -/
inductive Exchange : Expr → Expr → Prop where
  | refl (t) : Exchange t t
  | symm : Exchange s t → Exchange t s
  | trans : Exchange s t → Exchange t u → Exchange s u
  | branches : Exchange l a → Exchange r b → Exchange (.branch l r) (.branch a b)
  | swap : Exchange (.branch (.branch a b) (.branch c d)) (.branch (.branch a c) (.branch b d))

def hasLeft : Expr → Prop
  | .branch a b => hasLeft a ∨ hasLeft b
  | .bind [] (.inj true .unit) => True
  | _ => False

theorem Exchange.invariant {s t} (p : Exchange s t) : hasLeft s ↔ hasLeft t := by
  induction p with
  | refl => exact Iff.rfl
  | symm _ h => exact h.symm
  | trans _ _ i j => exact i.trans j
  | branches _ _ i j => exact or_congr i j
  | swap =>
    simp only [hasLeft]
    constructor <;> intro h <;> rcases h with (h|h)|(h|h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

theorem distinct_bodies : ¬ Exchange (body special) (body blank) := by
  intro h
  have p : hasLeft (body special) := Or.inl (Or.inr (Or.inl (Or.inr trivial)))
  have q := h.invariant.mp p
  simp [body, blank, lit, hasLeft] at q

/-- Exactly the finite test of the canonicity implication recorded here.
    The connection of this small fragment to Figure 5 is explained on paper. -/
theorem local_failure :
    J [] (base.map shift) (.invN (.down Bit)) (saturated special) ∧
    J [] (base.map shift) (.invN (.down Bit)) (saturated blank) ∧
    ¬ Exchange (body special) (body blank) ∧
    erase (saturated special) = some (program special) ∧
    erase (saturated blank) = some (program blank) ∧
    BetaEta (program special) (program blank) ∧
    Contextual (program special) (program blank) :=
  ⟨certificate _, certificate _, distinct_bodies, erased _, erased _, same_program, same_observations⟩

end P15.Focused
