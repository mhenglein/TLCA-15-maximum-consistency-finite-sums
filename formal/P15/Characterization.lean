import P15.Separation

namespace P15

variable {Γ Δ : Cx} {A B : Ty}

def thenMap (M N : Assignment) : Assignment := fun i => (M i).inst N

theorem Ty.twice (M N : Assignment) (A : Ty) :
    (A.inst M).inst N = A.inst (thenMap M N) := by
  induction A <;> simp only [inst, *] <;> rfl

theorem twice_ctx (M N : Assignment) (Γ : Cx) :
    ctx N (ctx M Γ) = ctx (thenMap M N) Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp only [ctx, List.map_cons, Ty.twice]; exact congrArg (List.cons _) ih

theorem Var.twice (M N : Assignment) (x : Var Γ A) :
    HEq ((x.inst M).inst N) (x.inst (thenMap M N)) := by
  induction x <;> simp only [inst] <;>
    congr 1 <;> first | assumption | exact twice_ctx _ _ _ | exact Ty.twice _ _ _

theorem Tm.twice (M N : Assignment) (t : Tm Γ A) :
    HEq ((t.inst M).inst N) (t.inst (thenMap M N)) := by
  induction t <;> simp only [inst]
  case var x => congr 1 <;> first | exact twice_ctx _ _ _ | exact Ty.twice _ _ _ | exact x.twice M N
  all_goals congr 1 <;> first | assumption | exact twice_ctx _ _ _ | exact Ty.twice _ _ _

theorem agree_transport {s t : Tm Γ A} {u v : Tm Δ B} (c : Γ = Δ) (a : A = B)
    (p : HEq s u) (q : HEq t v) (e : Agree emptyAtoms u v) : Agree emptyAtoms s t := by
  subst Δ B
  rw [eq_of_heq p, eq_of_heq q]
  exact e

theorem finite_ambiguous : Ambiguous FiniteEq := by
  intro M Γ A s t h N n
  exact agree_transport (twice_ctx M N Γ) (A.twice M N) (s.twice M N) (t.twice M N)
    (h (thenMap M N) (fun i => n.ty (M i)))

theorem finite_candidate : Candidate FiniteEq where
  contains := fun _ _ _ _ e => eta_finite (beta_subset true e)
  symm := fun _ _ _ _ e M m g => (e M m g).symm
  trans := fun _ _ _ _ _ e f M m g => (e M m g).trans (f M m g)
  plug := by
    intro Γ A Δ B c s t h M m
    rw [Hole.inst_plug, Hole.inst_plug]
    exact (c.inst M).preserve (h M m)
  wk := by
    intro Γ A B s t h M m g
    rw [Tm.inst_wk, Tm.inst_wk]
    let d : Valuation (ctx M Γ) := fun _ x => g (.vs x)
    exact (Tm.eval_ren _ _ d g (by intro _ x; rfl)).trans
      ((h M m d).trans (Tm.eval_ren _ _ d g (by intro _ x; rfl)).symm)
  types := finite_ambiguous
  consistent := by
    intro h
    have impossible : Sum.inl (β := Unit) () = Sum.inr () :=
      h (yes (Γ := [])) no (fun _ => .zero) (fun _ => trivial) .nil
    cases impossible

theorem finite_maximum : Maximum FiniteEq :=
  ⟨finite_candidate, fun _ h => candidate_finite h⟩

/-- In this calculus even the weaker statement implies finite completeness,
    because the finite theory itself is an admissible extension. -/
theorem maximal_iff_finite : Maximal BetaEta ↔ FiniteCompleteness :=
  ⟨fun m => m.2 FiniteEq finite_candidate eta_finite, fun f => maximal (reflection_iff_finite.mpr f)⟩

theorem maximum_iff_maximal : Maximum BetaEta ↔ Maximal BetaEta :=
  ⟨Maximum.maximal, fun m => maximum (reflection_iff_finite.mpr (maximal_iff_finite.mp m))⟩

theorem maximum_iff_finite : Maximum BetaEta ↔ FiniteCompleteness :=
  maximum_iff_maximal.trans maximal_iff_finite

end P15
