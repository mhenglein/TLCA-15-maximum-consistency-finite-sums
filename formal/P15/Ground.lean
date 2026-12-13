import P15.Characterization
import P15.Retractions

namespace P15
open Tm

variable {Γ : Cx} {A B : Ty}

theorem closed_ext (a : A.ground) (s t : Tm [] A) (e : run s = run t) : BetaEta s t := by
  induction A with
  | atom => exact False.elim a
  | zero => exact .zeroη rfl s s t
  | one => exact (Conv.oneη rfl s).trans (Conv.oneη rfl t).symm
  | prod X Y i j =>
    have l : run (fst s) = run (fst t) := congrArg Prod.fst e
    have r : run (snd s) = run (snd t) := congrArg Prod.snd e
    exact (Conv.prodη rfl s).trans ((pairCongr (i a.1 _ _ l) (j a.2 _ _ r)).trans
      (Conv.prodη rfl t).symm)
  | arr X Y _ i =>
    refine (Conv.arrη rfl s).trans ((lamCongr ?_).trans (Conv.arrη rfl t).symm)
    apply (ground_small a.1).dense
    intro x
    simp only [fill, sub, wk_cons, sub_ids, Sub.cons]
    exact i a.2 _ _ (congrFun e _)
  | sum X Y i j =>
    rcases closedGood s with ⟨x, l, _⟩ | ⟨x, l, _⟩ <;>
      rcases closedGood t with ⟨y, r, _⟩ | ⟨y, r, _⟩
    all_goals
      have p := (sound (V := emptyAtoms) l .nil).symm.trans (e.trans (sound r .nil))
      simp only [eval] at p
    · have h := i a.1 x y (Sum.inl.inj p)
      exact (beta_subset true l).trans ((Conv.plug (.left .here : Hole [] X [] (.sum X Y)) h).trans
        (beta_subset true r).symm)
    · cases p
    · cases p
    · have h := j a.2 x y (Sum.inr.inj p)
      exact (beta_subset true l).trans ((Conv.plug (.right .here : Hole [] Y [] (.sum X Y)) h).trans
        (beta_subset true r).symm)

/-- Parameters and result are ground. Internal annotations need not be. -/
theorem ground_complete (γ : GroundCtx Γ) (a : A.ground)
    (s t : Tm Γ A) (e : Agree emptyAtoms s t) : BetaEta s t := by
  induction Γ with
  | nil => exact closed_ext a s t (e .nil)
  | cons X Γ ih =>
    apply (ground_small (γ X List.mem_cons_self)).dense
    intro x
    apply ih (fun _ h => γ _ (List.mem_cons_of_mem _ h))
    intro g
    rw [eval_fill, eval_fill]
    exact e _

def GroundInstances : Rel := fun {_ _} s t =>
  ∀ M : Assignment, GroundMap M → BetaEta (s.inst M) (t.inst M)

theorem finite_iff_instances {s t : Tm Γ A} : FiniteEq s t ↔ GroundInstances s t :=
  ⟨fun h M m => ground_complete (m.cx Γ) (m.ty A) _ _ (h M m),
    fun h M m => sound (h M m)⟩

theorem instances_maximum : Maximum GroundInstances := by
  have same : FiniteEq = GroundInstances := by
    funext _ _ s t
    exact propext finite_iff_instances
  rw [← same]
  exact finite_maximum

/-- The residual question has no semantic definitions and no competing
    theories. Do ground type substitutions jointly reflect beta-eta? -/
def JointReflection : Prop := Included GroundInstances BetaEta

theorem maximum_iff_joint : Maximum BetaEta ↔ JointReflection :=
  maximum_iff_finite.trans ⟨fun c _ _ _ _ h => c (finite_iff_instances.mpr h),
    fun j _ _ _ _ h => j (finite_iff_instances.mp h)⟩

theorem candidate_ground {R : Rel} (h : Candidate R) (γ : GroundCtx Γ) (a : A.ground)
    {s t : Tm Γ A} (e : R s t) : BetaEta s t := by
  apply ground_complete γ a
  intro g
  letI := (present _ a).values.eq
  by_cases same : s.eval g = t.eval g
  · exact same
  · obtain ⟨c,l,r⟩ := separate γ a s t g same
    have impossible := h.reflectBool dropBinder boolCanonical (h.plug c e)
    exact False.elim (different false (l.symm.trans (impossible.trans r)))

end P15
