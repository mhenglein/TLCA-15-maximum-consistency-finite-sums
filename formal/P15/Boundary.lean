import P15.Algorithm
import P15.Examples

namespace P15.Boundary
open Tm Examples

abbrev iters := [Ty.arr X X, X]
def endo : Tm iters (.arr X X) := var .vz
def arg : Tm iters X := var (.vs .vz)
def once : Tm iters X := app endo arg
def thrice : Tm iters X := app endo (app endo once)

theorem beyond : ¬ Inputs iters := by
  intro h
  rcases h _ List.mem_cons_self with a | b
  · exact a.1
  · exact b.1

theorem cube (f : D two → D two) (x : D two) : f (f (f x)) = f x := by
  have all (a b c : D two) : a = b ∨ b = c ∨ c = a := by
    change Sum Unit Unit at a b c
    cases a <;> cases b <;> cases c <;> simp <;> congr 1 <;> exact Subsingleton.elim _ _
  rcases all x (f x) (f (f x)) with h | h | h
  · rw [← h, ← h, ← h]
  · rw [← h, ← h]
  · exact congrArg f h

theorem bitsMiss : AtBits thrice once := fun g => cube (g .vz) (g (.vs .vz))

abbrev three := Ty.sum .one two
def triple : Assignment := fun _ => three
theorem triple_ground : GroundMap triple := fun _ => ⟨trivial, trivial, trivial⟩

def cycle : D three → D three
  | .inl _ => .inr (.inl ())
  | .inr (.inl _) => .inr (.inr ())
  | .inr (.inr _) => .inl ()

def v : Valuation (ctx triple iters) :=
  Env.push (A := .arr three three) (Env.push (A := three) .nil (Sum.inl ())) cycle

theorem threeDetect : (thrice.inst triple).eval v ≠ (once.inst triple).eval v := by
  change (Sum.inl (β := Sum Unit Unit) ()) ≠ Sum.inr (Sum.inl ())
  intro e; cases e

def witness : Separator triple thrice once :=
  let d := separate (triple_ground.cx iters) (triple_ground.ty X) _ _ v threeDetect
  ⟨d.val,d.property.1,d.property.2⟩

theorem distinct : ¬ BetaEta thrice once := witness.refute triple_ground

end P15.Boundary
