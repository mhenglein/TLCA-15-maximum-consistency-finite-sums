import P15.Discharge

/-! A finite test of a higher-order argument supplies a tuple of
    pool variables and asks for one base value. A row describes a
    curried call by a list of tests on each argument and its reply.
    It mentions names and base data only, never an unknown function. -/
namespace P15.Samples
open Transfer
variable {P : Cx} {A B : Ty} {M : Assignment}

def base : Ty → Ty
  | .arr _ B => base B
  | T => T

def Tuple (P : Cx) : Ty → Type
  | .arr A B => Var P A × Tuple P B
  | _ => Unit

abbrev Output (M : Assignment) (A : Ty) := V M (base A)
abbrev Test (P : Cx) (M : Assignment) (A : Ty) := Tuple P A × Output M A

def Row (P : Cx) (M : Assignment) : Ty → Type
  | .arr A B => List (Test P M A) × Row P M B
  | T => V M T

abbrev Store (P : Cx) (M : Assignment) := ∀ ⦃A⦄, Var P A → V M A
abbrev Rules (P : Cx) (M : Assignment) := ∀ ⦃A⦄, Var P A → List (Row P M A)

def read (e : Store P M) : (A : Ty) → V M A → Tuple P A → Output M A
  | .arr _ B, f, (x,xs) => read e B (f (e x)) xs
  | .atom _, v, _ | .zero, v, _ | .one, v, _ | .prod _ _, v, _ | .sum _ _, v, _ => v

def Meets (e : Store P M) (A : Ty) (t : List (Test P M A)) (v : V M A) :=
  ∀ i ∈ t, read e A v i.1 = i.2

def Conflict (s t : List (Test P M A)) :=
  ∃ i j, i ∈ s ∧ j ∈ t ∧ i.1 = j.1 ∧ i.2 ≠ j.2

theorem clash {s t : List (Test P M A)} {e : Store P M} {x : V M A}
    (a : Meets e A s x) (b : Meets e A t x) : ¬ Conflict (A := A) s t := by
  rintro ⟨i,j,u,v,h,k⟩
  exact k ((a i u).symm.trans ((congrArg (read e A x) h).trans (b j v)))

def Compatible (P : Cx) (M : Assignment) : (A : Ty) → Row P M A → Row P M A → Prop
  | .arr A B, (s,u), (t,v) => Conflict (A := A) s t ∨ Compatible P M B u v
  | _, s, t => s = t

def Coherent (P : Cx) (M : Assignment) (A : Ty) (rs : List (Row P M A)) :=
  ∀ r ∈ rs, ∀ s ∈ rs, Compatible P M A r s

def Valid (R : Rules P M) := ∀ ⦃A⦄ (x : Var P A), Coherent P M A (R x)

def Serves (e : Store P M) : (A : Ty) → Row P M A → V M A → Prop
  | .arr A B, (s,t), f => ∀ x, Meets e A s x → Serves e B t (f x)
  | .atom _, r, x | .zero, r, x | .one, r, x | .prod _ _, r, x | .sum _ _, r, x => x = r

def Realizes (e : Store P M) (R : Rules P M) :=
  ∀ ⦃A⦄ (x : Var P A), ∀ r ∈ R x, Serves e A r (e x)

def meetsDec (m : GroundMap M) (e : Store P M) (A : Ty) (s : List (Test P M A))
    (v : V M A) : Decidable (Meets e A s v) := by
  letI := (present _ (m.ty (base A))).values.eq
  unfold Meets Output V
  infer_instance

def select (m : GroundMap M) (e : Store P M) (A B : Ty)
    (rs : List (Row P M (.arr A B))) (v : V M A) : List (Row P M B) :=
  (rs.filter (fun r => @decide _ (meetsDec m e A r.1 v))).map Prod.snd

theorem select_mem {m : GroundMap M} {e : Store P M}
    {rs : List (Row P M (.arr A B))} {v : V M A} {t : Row P M B} :
    t ∈ select m e A B rs v ↔ ∃ s, (s,t) ∈ rs ∧ Meets e A s v := by
  constructor
  · intro d
    obtain ⟨⟨s,u⟩,w,rfl⟩ := List.mem_map.mp d
    obtain ⟨a,b⟩ := List.mem_filter.mp w
    exact ⟨s,a,@of_decide_eq_true _ (meetsDec m e A s v) b⟩
  · rintro ⟨s,a,b⟩
    exact List.mem_map.mpr ⟨(s,t),List.mem_filter.mpr ⟨a,@decide_eq_true _ (meetsDec m e A s v) b⟩,rfl⟩

theorem selected {m : GroundMap M} {e : Store P M}
    {rs : List (Row P M (.arr A B))} {v : V M A}
    (h : Coherent P M (.arr A B) rs) : Coherent P M B (select m e A B rs v) := by
  intro r a s b
  obtain ⟨i,l,u⟩ := select_mem.mp a
  obtain ⟨j,k,w⟩ := select_mem.mp b
  exact (h _ l _ k).resolve_left (clash u w)

end P15.Samples
