import P15.Guard
import P15.Points

/-! Closed terms only. Simpson's 1995 formulation uses compatibility
    with application of a closed function. We assume just β and prove
    the maximum for this convention with finite products and sums. -/
namespace P15.Closed
open Tm
universe u v

abbrev Relation := ∀ ⦃A : Ty⦄, Tm [] A → Tm [] A → Prop

def restrict (R : Rel) : Relation := fun {_} s t => R s t

structure Congruence (R : Relation) : Prop where
  beta : ∀ ⦃A⦄ ⦃s t : Tm [] A⦄, Beta s t → R s t
  symm : ∀ ⦃A⦄ ⦃s t : Tm [] A⦄, R s t → R t s
  trans : ∀ ⦃A⦄ ⦃s t r : Tm [] A⦄, R s t → R t r → R s r
  observe : ∀ ⦃A B⦄ (f : Tm [] (.arr A B)) ⦃s t : Tm [] A⦄,
    R s t → R (.app f s) (.app f t)

def Typical (R : Relation) : Prop :=
  ∀ M : Assignment, ∀ ⦃A⦄ ⦃s t : Tm [] A⦄, R s t → R (s.inst M) (t.inst M)

def Consistent (R : Relation) : Prop := ∃ (A : Ty) (s t : Tm [] A), ¬ R s t

structure Candidate (R : Relation) : Prop extends Congruence R where
  types : Typical R
  consistent : Consistent R

def Maximum (E : Relation) : Prop :=
  Candidate E ∧ ∀ R : Relation, Candidate R → ∀ ⦃A⦄ ⦃s t : Tm [] A⦄, R s t → E s t

variable {A B : Ty} {R : Relation} {s t : Tm [] A}

theorem Congruence.refl (h : Congruence R) (s : Tm [] A) : R s s := h.beta (.refl _)

/-- A *closed* function can select arbitrary closed terms by β alone. -/
def select (s t : Tm [] A) : Tm [] (.arr two A) :=
  .lam (iteTm (.var .vz) s.wk t.wk)

theorem select_beta (s t : Tm [] A) (b : Tm [] two) :
    Beta (.app (select s t) b) (iteTm b s t) := by
  have h := Conv.appβ (e := false) (iteTm (.var .vz) s.wk t.wk) b
  unfold Tm.fill at h
  rw [ite_sub,wk_cons,wk_cons,sub_ids,sub_ids] at h
  exact h

theorem collapse (h : Congruence R) (e : R yes no) (s t : Tm [] A) : R s t := by
  have l := Conv.leftβ (e := false) (.star : Tm [] .one) s.wk (t.wk (B := .one))
  have r := Conv.rightβ (e := false) (.star : Tm [] .one) (s.wk (B := .one)) t.wk
  rw [dropBinder] at l r
  exact h.trans (h.beta ((select_beta s t yes).trans l).symm)
    (h.trans (h.observe (select s t) e) (h.beta ((select_beta s t no).trans r)))

theorem consistent_iff (h : Congruence R) : Consistent R ↔ ¬ R yes no := by
  constructor
  · rintro ⟨_,s,t,p⟩ e
    exact p (collapse h e s t)
  · exact fun e => ⟨two,yes,no,e⟩

/-- Non-totality and having an actual unequal closed pair agree
    constructively, since we can use the two fixed Boolean tags. -/
theorem nontotal_iff (h : Congruence R) :
    (¬ ∀ ⦃A⦄ (s t : Tm [] A), R s t) ↔ Consistent R := by
  rw [consistent_iff h]
  exact ⟨fun d e => d (fun _ s t => collapse h e s t),fun d k => d (k yes no)⟩

/-- Distinguish a pair by applying one closed function, so that we
    never require a competitor to act on open terms or on holes. -/
theorem observe_ground (a : A.ground) (ne : run s ≠ run t) :
    ∃ f : Tm [] (.arr A two), Beta (.app f s) yes ∧ Beta (.app f t) no := by
  let f := discriminate a s t ne
  exact ⟨f.val,f.property⟩

/-- Equality at a ground result follows from the closed function test.
    Internal annotations may still mention atoms. -/
theorem agree (h : Congruence R) (d : ¬ R yes no) (e : R s t)
    (a : A.ground) : Agree emptyAtoms s t := by
  intro g
  have nil : g = Env.nil := by funext _ x; cases x
  subst g
  letI := (present _ a).values.eq
  by_cases eq : run s = run t
  · exact eq
  obtain ⟨f,l,r⟩ := observe_ground a eq
  exact False.elim (d (h.trans (h.beta l.symm)
    (h.trans (h.observe f e) (h.beta r))))

end P15.Closed

namespace P15.Local

/-- Constructor compatibility without a structural weakening rule.
    The β relation itself is unchanged. -/
structure Rules (R : Rel) : Prop where
  contains : Included Beta R
  symm : ∀ ⦃Γ A⦄ ⦃s t : Tm Γ A⦄, R s t → R t s
  trans : ∀ ⦃Γ A⦄ ⦃s t u : Tm Γ A⦄, R s t → R t u → R s u
  plug : ∀ ⦃Γ A Δ B⦄ (c : Hole Γ A Δ B) ⦃s t⦄, R s t → R (c.plug s) (c.plug t)

variable {R : Rel}

theorem of_theory (h : Theory R) : Rules R :=
  ⟨h.contains,h.symm,h.trans,h.plug⟩

theorem onClosed (h : Rules R) : Closed.Congruence (Closed.restrict R) where
  beta := fun _ _ _ p => h.contains p
  symm := fun _ _ _ p => h.symm p
  trans := fun _ _ _ _ p q => h.trans p q
  observe := fun _ _ f _ _ p => h.plug (.appR f .here) p

theorem consistency (h : Theory R) :
    Consistent R ↔ Closed.Consistent (Closed.restrict R) := by
  rw [Closed.consistent_iff (onClosed (of_theory h))]
  exact ⟨fun d p => d (h.collapse dropBinder p),fun d p => d (p yes no)⟩

/-- Bind each variable on the competitor side. Only the target needs
    to reflect abstraction. The competitor need not admit open substitution. -/
theorem abstract_all (h : Rules R)
    (closed : ∀ ⦃A⦄ ⦃x y : Tm [] A⦄, R x y → BetaEta x y) : Included R BetaEta := by
  intro Γ A s t e
  induction Γ generalizing A with
  | nil => exact closed e
  | cons _ _ ih => exact lam_injective (ih (h.plug (.lam .here) e))

end P15.Local

namespace P15.Closed

/-- Weakening is used in the consistency field to rule out collapse
    of the closed tags. No such rule is required of a closed candidate. -/
theorem restrict_candidate {R : Rel} (h : P15.Candidate R) : Candidate (restrict R) :=
  ⟨Local.onClosed (Local.of_theory h.toTheory),fun M _ _ _ e => h.types M e,
    (Local.consistency h.toTheory).mp h.consistent⟩

/-- Only the closed instances of finite completeness are needed. -/
theorem maximum_of_finite
    (reflect : ∀ ⦃A⦄ ⦃s t : Tm [] A⦄, FiniteEq s t → BetaEta s t) :
    Maximum (restrict BetaEta) := by
  refine ⟨restrict_candidate (candidate true),?_⟩
  intro R h A s t e
  have d := (consistent_iff h.toCongruence).mp h.consistent
  exact reflect (fun M m => agree h.toCongruence d (h.types M e) (m.ty A))

end P15.Closed

namespace P15.Local

theorem maximum_of_closed (m : Closed.Maximum (Closed.restrict BetaEta)) : Maximum BetaEta :=
  ⟨candidate true,fun _ h => abstract_all (of_theory h.toTheory)
    (m.2 _ (Closed.restrict_candidate h))⟩

end P15.Local
