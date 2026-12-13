import P15.FinitePool

/-! A complete list of probes distinguishes unequal inputs over a
    full pool. In particular its truth tables are compatible rows. -/
namespace P15.Samples
open Transfer
variable {P : Cx} {M : Assignment} {A B : Ty} {e : Store P M}

def vars (A : Ty) : (P : Cx) → List (Var P A)
  | [] => []
  | B :: P =>
    let rest := (vars A P).map (fun v => Var.vs (B := B) v)
    if h : A = B then (h.symm ▸ (Var.vz : Var (B :: P) B)) :: rest else rest

theorem vars_all (x : Var P A) : x ∈ vars A P := by
  induction x with
  | vz => simp [vars]
  | vs x j =>
    rw [vars]
    split
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,j,rfl⟩)
    · exact List.mem_map.mpr ⟨x,j,rfl⟩

def tuples (P : Cx) : (A : Ty) → List (Tuple P A)
  | .arr A B => (vars A P).flatMap fun x => (tuples P B).map (Prod.mk x)
  | .atom _ | .zero | .one | .prod _ _ | .sum _ _ => [()]

theorem tuples_all (P : Cx) (A : Ty) (i : Tuple P A) : i ∈ tuples P A := by
  induction A with
  | arr A B _ j =>
    exact List.mem_flatMap.mpr ⟨i.1,vars_all _,List.mem_map.mpr ⟨i.2,j _,rfl⟩⟩
  | atom | zero | one | prod | sum => exact List.mem_singleton.mpr rfl

def tests (e : Store P M) (A : Ty) (x : V M A) : List (Test P M A) :=
  (tuples P A).map (fun i => (i,read e A x i))

theorem reads_inj (a : Full e A) (x y : V M A)
    (h : ∀ i, read e A x i = read e A y i) : x = y := by
  induction A with
  | arr A B _ j =>
    funext v
    obtain ⟨w,rfl⟩ := a.l A (root_mem A) v
    exact j a.r _ _ (fun i => h (w,i))
  | atom | zero | one | prod | sum => exact h ()

theorem disagree (m : GroundMap M) (a : Full e A) (x y : V M A) (d : x ≠ y) :
    Conflict (A := A) (tests e A x) (tests e A y) := by
  letI : DecidableEq (Output M A) := (present _ (m.ty (base A))).values.eq
  cases scan (fun i => read e A x i = read e A y i) (tuples P A) with
  | all h => exact False.elim (d (reads_inj a _ _ (fun i => h i (tuples_all _ _ i))))
  | found w =>
    exact ⟨(w.val,read e A x w.val),(w.val,read e A y w.val),
      List.mem_map.mpr ⟨_,tuples_all _ _ w.val,rfl⟩,
      List.mem_map.mpr ⟨_,tuples_all _ _ w.val,rfl⟩,rfl,w.property⟩

def graph (m : GroundMap M) (e : Store P M) : (A : Ty) → V M A → List (Row P M A)
  | .arr A B, f =>
    (present _ (m.ty A)).values.elems.flatMap fun v =>
      (graph m e B (f v)).map (Prod.mk (tests e A v))
  | .atom _, x | .zero, x | .one, x | .prod _ _, x | .sum _ _, x => [x]

theorem graph_mem {m : GroundMap M} {f : V M (.arr A B)} {r : Row P M (.arr A B)} :
    r ∈ graph m e (.arr A B) f ↔ ∃ x, ∃ t ∈ graph m e B (f x), (tests e A x,t) = r := by
  constructor
  · intro h
    obtain ⟨x,_,l⟩ := List.mem_flatMap.mp h
    exact ⟨x,List.mem_map.mp l⟩
  · rintro ⟨x,t,l,rfl⟩
    exact List.mem_flatMap.mpr ⟨x,(present _ (m.ty A)).values.covers _,List.mem_map.mpr ⟨t,l,rfl⟩⟩

theorem consistent (m : GroundMap M) (a : Full e A) (x : V M A) :
    Coherent P M A (graph m e A x) := by
  induction A with
  | arr A B _ j =>
    intro r l s k
    obtain ⟨v,t,u,rfl⟩ := graph_mem.mp l
    obtain ⟨w,b,c,rfl⟩ := graph_mem.mp k
    letI : DecidableEq (V M A) := (present _ (m.ty A)).values.eq
    by_cases d : v = w
    · subst w
      exact Or.inr (j a.r _ t u b c)
    · exact Or.inl (disagree m a.l _ _ d)
  | atom | zero | one | prod | sum =>
    intro r u s v
    exact (List.mem_singleton.mp u).trans (List.mem_singleton.mp v).symm

def graphs (m : GroundMap M) (e : Store P M) : Rules P M :=
  fun A x => graph m e A (e x)

end P15.Samples
