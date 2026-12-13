import P15.Representation
import P15.Payload

/-! At a fixed diagram, agreement at the key of a complete call
    gives equality under the guard, provided this is already known
    one rank down for all the arguments. -/
namespace P15.Diagrams
open Tm SyntaxRel LongForms
variable {Γ Δ : Cx} {S : World} {A B C : Ty} {n : Nat}
variable {e : Env Γ S} {d : Diagram n S} {p : Tm Γ two}

def Faithful (e : Env Γ S) := ∀ ⦃A⦄ (x y : Var Γ A), e x = e y → x = y

theorem Faithful.push (h : Faithful e) (A : Ty) : Faithful (e.push A) := by
  intro B x y k
  cases x <;> cases y
  · rfl
  · cases k
  · cases k
  · exact congrArg Var.vs (h _ _ ((named _).inj (old _ _) k))

def Has (e : Env Γ S) : {n : Nat} → Diagram n S → (A : Ty) →
    Tm Γ A → (prior n A).Obj S → Prop
  | 0, _, _, _, _ => False
  | _+1, d, _, x, t => ∃ a : Ranked _ false x, a.read e (cut d) = t

def Lower (e : Env Γ S) (d : Diagram n S) (p : Tm Γ two) :=
  ∀ ⦃A⦄ (x y : Tm Γ A) (v : (prior n A).Obj S), Has e d A x v →
    Has e d A y v → Tracking.Along p x y

def Saturated (e : Env Γ S) (d : Diagram n S) (z : Tm Γ C) :
    (A : Ty) → Tm Γ A → Tail n S C A → Prop
  | .arr A B, f, t => ∃ x : Tm Γ A, Has e d A x t.1 ∧ Saturated e d z B (f.app x) t.2
  | A, f, _ => A = C ∧ HEq f z

theorem Saturated.congr (l : Lower e d p)
    {s t : Tm Γ A} {z w : Tm Γ C} {u : Tail n S C A} (a : Saturated e d z A s u)
    (b : Saturated e d w A t u) (h : Tracking.Along p s t) : Tracking.Along p z w := by
  induction A with
  | arr A B _ ih =>
    obtain ⟨x,i,r⟩ := a
    obtain ⟨y,j,q⟩ := b
    exact ih r q (h.app (l _ _ _ i j))
  | _ =>
    obtain ⟨rfl,i⟩ := a
    obtain ⟨_,j⟩ := b
    cases eq_of_heq i
    cases eq_of_heq j
    exact h

def Exposes (e : Env Γ S) (d : Diagram n S) (s : Tm Γ A) :
    (b : Bool) → Answer n S A b → Prop
  | false, _ => True
  | true, k => ∀ {C} (z : Tm Γ C) (u : Tail n S C A), Saturated e d z A s u →
    ∃ (T : Ty) (x : Var Γ T) (t : Tail n S C T),
      k C u = pack n (e x) C t ∧ Saturated e d z T (var x) t

theorem expose {s : Tm Γ A} {b} (a : Ranked n b s) (e : Env Γ S) (d : Diagram n S) :
    Exposes e d s b (a.read e d) := by
  induction a generalizing S with
  | head x _ => exact fun _ u q => ⟨_,x,u,rfl,q⟩
  | arg i j a _ =>
    intro C z u q
    exact a e d z (j.read e (cut d),u) ⟨_,⟨j,rfl⟩,q⟩
  | _ => exact True.intro

theorem match_head (h : Faithful e) (l : Lower e d p) {z w : Tm Γ C}
    {x : Var Γ A} {y : Var Γ B} {t : Tail n S C A} {u : Tail n S C B}
    (eq : pack n (e x) C t = pack n (e y) C u)
    (v : Saturated e d z A (var x) t) (r : Saturated e d w B (var y) u) :
    Tracking.Along p z w := by
  have a : (⟨A,e x,t⟩ : Calls (inputs (prior n) C) S) = ⟨B,e y,u⟩ := by
    cases n <;> exact eq
  have g : A = B := congrArg Sigma.fst a
  subst B
  have m : (e x,t) = (e y,u) := eq_of_heq (Sigma.mk.inj a).2
  obtain ⟨j,rfl⟩ := Prod.mk.inj m
  cases h _ _ j
  exact v.congr l r (.refl _)

theorem same_call (h : Faithful e) (l : Lower e d p)
    {z w : Tm Γ C} (b : C = Z ∨ C = two) (i : Ranked n true z) (j : Ranked n true w)
    (t : Tail n S C C) (eq : i.read e d C t = j.read e d C t) :
    Tracking.Along p z w := by
  have stop (x : Tm Γ C) : Saturated e d x C x t := by
    rcases b with rfl|rfl <;> exact ⟨rfl,HEq.rfl⟩
  obtain ⟨_,x,v,g,r⟩ := expose i e d z t (stop z)
  obtain ⟨_,y,u,k,q⟩ := expose j e d w t (stop w)
  exact match_head h l (g.symm.trans (eq.trans k)) r q

end P15.Diagrams
