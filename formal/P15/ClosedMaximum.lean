import P15.ClosedTerms
import P15.BranchInstances
import P15.Simpson

/-! It suffices to change one atom occurring in the *type* of
    a closed equation to a ground type. Type annotations internal
    to the compared terms need not be included in this test. -/
namespace P15.Closed
open Support SyntaxRel
variable {A B : Ty} {R : Relation} {s t : Tm [] A}

/-- A local requirement on substitution. -/
def Step (R : Relation) : Prop :=
  ∀ ⦃A⦄ ⦃s t : Tm [] A⦄, R s t → ∀ i ∈ names A, ∀ B : Ty, B.ground →
    R (s.inst (replaceAtom i B)) (t.inst (replaceAtom i B))

theorem of_typical (a : Typical R) : Step R :=
  fun _ _ _ e i _ B _ => a (replaceAtom i B) e

theorem ground_iff (A : Ty) : A.ground ↔ names A = [] := by
  induction A <;> simp [Ty.ground,names, *]

theorem unchanged (M : Assignment) (a : A.ground) : A.inst M = A := by
  induction A with
  | atom => exact False.elim a
  | one | zero => rfl
  | arr _ _ l r | prod _ _ l r | sum _ _ l r => simp only [Ty.inst,l a.1,r a.2]

theorem compose (M : Assignment) (g : GroundMap M) (i : Nat) :
    thenMap (replaceAtom i (M i)) M = M := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [thenMap,replaceAtom,if_true,unchanged M (g i)]
  · simp only [thenMap,replaceAtom,if_neg h,Ty.inst]

/-- Pre-instantiating one name does not change the final instance.
    This is an equality of whole terms, including every annotation.
    It needs no condition on which names occur in the result type. -/
theorem absorb {Γ : Cx} (M : Assignment) (g : GroundMap M) (i : Nat) (w : Tm Γ A) :
    HEq ((w.inst (replaceAtom i (M i))).inst M) (w.inst M) := by
  have e := w.twice (replaceAtom i (M i)) M
  rw [compose M g i] at e
  exact e

theorem remaining (A : Ty) (b : B.ground) (i j : Nat)
    (h : j ∈ names (A.inst (replaceAtom i B))) : j ∈ names A ∧ j ≠ i := by
  induction A with
  | atom k =>
    by_cases p : k = i
    · simp [Ty.inst,replaceAtom,p,(ground_iff B).mp b] at h
    · simp [Ty.inst,replaceAtom,p,names] at h
      subst j
      exact ⟨List.mem_cons_self,p⟩
  | one | zero => cases h
  | arr _ _ l r | prod _ _ l r | sum _ _ l r =>
    simp only [Ty.inst,names,List.mem_append] at h ⊢
    exact h.elim (fun q => ⟨.inl (l q).1,(l q).2⟩) (fun q => ⟨.inr (r q).1,(r q).2⟩)

theorem at_ground (h : Congruence R) (d : ¬ R yes no) (e : R s t)
    (a : A.ground) : BetaEta s t := by
  apply ground_complete (by simp [GroundCtx]) a
  intro g
  have nil : g = Env.nil := by funext _ x; cases x
  subst g
  letI := (present _ a).values.eq
  by_cases eq : run s = run t
  · exact eq
  obtain ⟨f,l,r⟩ := observe_ground a eq
  exact False.elim (d (h.trans (h.beta l.symm)
    (h.trans (h.observe f e) (h.beta r))))

theorem descend (h : Congruence R) (m : Step R) (d : ¬ R yes no)
    (M : Assignment) (g : GroundMap M) (xs : List Nat) (k : ∀ i ∈ names A, i ∈ xs)
    (e : R s t) : Agree emptyAtoms (s.inst M) (t.inst M) := by
  induction xs generalizing A with
  | nil =>
    have a : A.ground := by
      apply (ground_iff A).mpr
      cases f : names A with
      | nil => rfl
      | cons x l => exact False.elim (List.not_mem_nil (k x (by rw [f]; exact List.mem_cons_self)))
    exact eta_finite (at_ground h d e a) M g
  | cons i xs ih =>
    by_cases seen : i ∈ names A
    · let N := replaceAtom i (M i)
      have j : ∀ x ∈ names (A.inst N), x ∈ xs := by
        intro x p
        obtain ⟨q,w⟩ := remaining A (g i) i x p
        exact (List.mem_cons.mp (k x q)).resolve_left w
      have v := ih j (m e i seen (M i) (g i))
      have a : (A.inst N).inst M = A.inst M :=
        (A.twice N M).trans (congrArg A.inst (compose M g i))
      exact agree_transport rfl a.symm (absorb M g i s).symm (absorb M g i t).symm v
    · apply ih _ e
      intro x p
      exact (List.mem_cons.mp (k x p)).resolve_left (fun a => seen (a ▸ p))

theorem upper (h : Congruence R) (m : Step R)
    (d : ¬ R yes no) (e : R s t) : BetaEta s t := by
  apply Diagrams.fullMaximum.2 _ finite_candidate
  intro M g
  exact descend h m d M g (names A) (fun _ p => p) e

/-! Maximum for relations on closed terms. -/
universe u v

theorem member : Candidate (restrict Categorical.{u,v}) where
  beta := fun _ _ _ p => P15.simpson.1.contains p
  symm := fun _ _ _ p => P15.simpson.1.symm p
  trans := fun _ _ _ _ p q => P15.simpson.1.trans p q
  observe := fun _ _ f _ _ p => P15.simpson.1.plug (.appR f .here) p
  types := fun M _ _ _ p => P15.simpson.1.types M p
  consistent := by
    refine ⟨two,yes,no,?_⟩
    rw [identification]
    exact different true

theorem simpson : Maximum (restrict Categorical.{u,v}) := by
  refine ⟨member,?_⟩
  intro R h A s t e
  rw [identification]
  exact upper h.toCongruence (of_typical h.types)
    ((consistent_iff h.toCongruence).mp h.consistent) e

end P15.Closed
