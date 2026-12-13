import P15.CatSound

/-! Varying the interpretation of atoms. The domains and codomains on
    the two sides are propositionally equal, so we compare the arrows
    by heterogeneous equality until their endpoints match. -/
namespace P15.BCCC
variable (C : BCCC) (V : Nat → C.Obj) (M : Assignment) {Γ : Cx} {A : Ty}

def reassign (i : Nat) := C.obj V (M i)

theorem obj_inst (A : Ty) : C.obj V (A.inst M) = C.obj (C.reassign V M) A := by
  induction A <;> simp only [Ty.inst,obj, *] <;> rfl

theorem context_inst (Γ : Cx) :
    C.context V (ctx M Γ) = C.context (C.reassign V M) Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    simp only [ctx,List.map_cons,context,C.obj_inst]
    exact congrArg (fun X => C.prod X _) ih

theorem proj_inst (x : Var Γ A) :
    HEq (C.proj V (x.inst M)) (C.proj (C.reassign V M) x) := by
  induction x <;> simp only [Var.inst,proj]
  all_goals
    congr 1
    all_goals first
      | assumption
      | rw [← C.context_inst V M] <;> rfl
      | rw [← C.obj_inst V M] <;> rfl
      | congr 1 <;> first | exact C.obj_inst V M _ | exact C.context_inst V M _

theorem den_inst (t : Tm Γ A) :
    HEq (C.den V (t.inst M)) (C.den (C.reassign V M) t) := by
  induction t <;> simp only [Tm.inst,den]
  case var x => exact C.proj_inst V M x
  all_goals
    congr 1
    all_goals first
      | assumption
      | rw [← C.context_inst V M] <;> rfl
      | rw [← C.obj_inst V M] <;> rfl
      | congr 1 <;> first | exact C.obj_inst V M _ | exact C.context_inst V M _

/-- All interpretations in one fixed category. -/
def Valid : Rel := fun {_ _} s t => ∀ U : Nat → C.Obj, C.den U s = C.den U t

theorem ambiguous : Ambiguous C.Valid := by
  intro M Γ A s t h V
  exact eq_of_heq ((C.den_inst V M s).trans
    ((heq_of_eq (h (C.reassign V M))).trans (C.den_inst V M t).symm))

theorem theory : Theory C.Valid where
  contains := fun _ _ _ _ p V => C.sound V p
  symm := fun _ _ _ _ e V => (e V).symm
  trans := fun _ _ _ _ _ e f V => (e V).trans (f V)
  plug := fun _ _ _ _ c _ _ e V => C.preserve V c (e V)
  wk := by
    intro Γ A B s t h V
    rw [C.den_wk,C.den_wk,h V]

/-- The only obstruction to consistency is being a preorder. -/
theorem total_iff : Total C.Valid ↔ C.Thin := by
  constructor
  · intro total X Y f g
    let a := Ty.atom 0
    let x : Tm [a,a] a := .var .vz
    let y : Tm [a,a] a := .var (.vs .vz)
    have e : (C.snd : C.Hom (C.prod (C.prod C.one Y) Y) Y) = C.seq C.fst C.snd :=
      total x y (fun _ => Y)
    have p := congrArg (C.seq (C.pair (C.pair C.terminal g) f)) e
    rw [C.pair_snd,← C.assoc,C.pair_fst,C.pair_snd] at p
    exact p
  · intro h Γ A s t V
    exact h _ _ _ _

theorem candidate (h : ¬ C.Thin) : Candidate C.Valid :=
  ⟨C.theory,C.ambiguous,fun e => h (C.total_iff.mp e)⟩

end P15.BCCC
