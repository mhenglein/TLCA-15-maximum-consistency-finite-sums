import P15.Guard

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
  let p := present A a
  letI := p.values.eq
  let k : D A → Tm [A] two := fun x => if run s = x then yes else no
  let test := p.read (var .vz : Tm [A] A) k
  let f : Tm [] (.arr A two) := lam test.val
  have result (w : Tm [] A) : run (app f w) =
      (k (run w)).eval (Env.push .nil (run w)) := test.property _
  refine ⟨f,run_yes ?_,run_no ?_⟩
  · rw [result,show k (run s) = yes from if_pos rfl]
    rfl
  · rw [result,show k (run t) = no from if_neg ne]
    rfl

end P15.Closed
