import P15.GuardReflection
import P15.TraceCriterion

/-! Every path is refutable or has an accepting diagram. It remains
    to realize such an acceptance by compatible rows in a finite pool. -/
namespace P15.Diagrams
open Tm SyntaxRel LongForms
variable {Γ : Cx} {S : World} {A : Ty} {n : Nat}
variable {e : Env Γ S} {p : Tm Γ two} {s t : Tm Γ A}

def namesOf : Cx → World
  | [] => ⟨Empty,Listing.empty,fun x => nomatch x⟩
  | A :: Γ => (namesOf Γ).add (oneName A)

def assignNames : (Γ : Cx) → Env Γ (namesOf Γ)
  | [] => fun _ x => nomatch x
  | A :: Γ => (assignNames Γ).push A

theorem naming (c : ∀ ⦃A⦄, Var Γ A → Simple A) : Naming (assignNames Γ) := by
  induction Γ with
  | nil =>
    refine ⟨?_,?_,?_⟩
    · intro A x; exact nomatch (show Empty from x.val)
    · intro A x; cases x
    · intro x; exact nomatch (show Empty from x)
  | cons A Γ ih => exact (ih (fun _ x => c (.vs x))).push (c .vz)

theorem equation_or_difference (w : Naming e) (i : Ranked n false s) (j : Ranked n false t) :
    BetaEta s t ∨ ∃ d, i.read e d ≠ j.read e d := by
  let f := ((keys n two).list S).arr Coordinates.bool
  let l := (table (keys n) A).list S
  letI := (f.arr l).eq
  let a : Diagram n S → (table (keys n) A).Obj S := i.read e
  let b : Diagram n S → (table (keys n) A).Obj S := j.read e
  by_cases h : a = b
  · exact .inl (reflect_all w i j (congrFun h))
  · exact .inr (differ f l a b h)

theorem refute_or_accept (w : Naming e) (i : Ranked n false p) :
    BetaEta p no ∨ ∃ d, i.read e d = true := by
  rcases equation_or_difference w i .no with h|⟨d,h⟩
  · exact .inl h
  · refine .inr ⟨d,?_⟩
    cases g : (i.read e d : Bool)
    · exact False.elim (h g)
    · rfl

theorem diagram_of_trace (w : Naming e) (i : Ranked n false p) (h : Samples.accepts p) :
    ∃ d, i.read e d = true :=
  (refute_or_accept w i).resolve_left (fun g => Samples.not_finite h (eta_finite g))

def DiagramAcceptance : Prop :=
  ∀ {Γ} {p : Tm Γ two}, (∀ ⦃A⦄, Var Γ A → Simple A) →
    Tm Γ Z → Tracking.Path p → ∀ {n} (i : Ranked n false p) d,
    i.read (assignNames Γ) d = true → Samples.accepts p

theorem trace_of_diagrams (a : DiagramAcceptance) : Samples.TraceReflection := by
  intro Γ p c z r h
  obtain ⟨n,u⟩ := rank_exists (Samples.path_long r)
  obtain ⟨i⟩ := u n (Nat.le_refl _)
  rcases refute_or_accept (naming c) i with q|⟨d,g⟩
  · exact q
  · exact False.elim (h (a c z r i d g))

theorem fixed_of_diagrams (a : DiagramAcceptance) : Transfer.FixedReflection :=
  Samples.fixed_iff_traces.mpr (trace_of_diagrams a)

theorem maximum_of_diagrams (a : DiagramAcceptance) : Maximum BetaEta :=
  Samples.maximum_iff_traces.mpr (trace_of_diagrams a)

end P15.Diagrams
