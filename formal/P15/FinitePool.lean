import P15.Traces

/-! Conversely, any given finite model has a pool naming every
    element at the relevant types. Names may be repeated. -/
namespace P15.Samples
open Transfer
variable {Γ P : Cx} {M : Assignment} {A B : Ty}

def children : Ty → Cx
  | .arr A B => .arr A B :: (children A ++ children B)
  | T => [T]

theorem root_mem (T : Ty) : T ∈ children T := by cases T <;> exact List.mem_cons_self

theorem children_sub (T : Ty) (h : A ∈ children T) : ∀ B ∈ children A, B ∈ children T := by
  induction T with
  | arr X Y i j =>
    rw [children] at h ⊢
    rcases List.mem_cons.mp h with rfl | w
    · rw [children]; exact fun _ v => v
    rcases List.mem_append.mp w with u | v
    · exact fun _ z => List.mem_cons_of_mem _ (List.mem_append_left _ (i u _ z))
    · exact fun _ z => List.mem_cons_of_mem _ (List.mem_append_right _ (j v _ z))
  | atom | zero | one | prod | sum =>
    obtain rfl := List.mem_singleton.mp h
    exact fun _ v => v

abbrev pool (M : Assignment) := List (Σ A, V M A)

def bank (m : GroundMap M) (Γ : Cx) : pool M :=
  (Γ.flatMap children).flatMap (fun A =>
    (present _ (m.ty A)).values.elems.map (fun v => ⟨A,v⟩))

def types (xs : pool M) : Cx := xs.map Sigma.fst

def values : (xs : pool M) → Store (types xs) M
  | [], _, x => nomatch x
  | ⟨_,v⟩ :: _, _, .vz => v
  | _ :: xs, _, .vs x => values xs x

theorem bank_mem {m : GroundMap M} {v : V M A} :
    Sigma.mk A v ∈ bank m Γ ↔ A ∈ Γ.flatMap children := by
  constructor
  · intro h
    obtain ⟨T,l,w⟩ := List.mem_flatMap.mp h
    obtain ⟨u,_,d⟩ := List.mem_map.mp w
    cases d
    exact l
  · intro a
    exact List.mem_flatMap.mpr ⟨A,a,List.mem_map.mpr ⟨v,(present _ (m.ty A)).values.covers v,rfl⟩⟩

theorem named {xs : pool M} {v : V M A} (h : Sigma.mk A v ∈ xs) :
    ∃ x : Var (types xs) A, values xs x = v := by
  induction xs with
  | nil => cases h
  | cons w xs i =>
    rcases List.mem_cons.mp h with rfl | l
    · exact ⟨.vz,rfl⟩
    obtain ⟨x,k⟩ := i l
    exact ⟨.vs x,k⟩

theorem var_mem (x : Var Γ A) : A ∈ Γ := by
  induction x with
  | vz => exact List.mem_cons_self
  | vs _ i => exact List.mem_cons_of_mem _ i

def Full (e : Store P M) (A : Ty) :=
  ∀ B ∈ children A, ∀ v : V M B, ∃ x : Var P B, e x = v

theorem Full.l {e : Store P M} (a : Full e (.arr A B)) : Full e A :=
  fun _ h => a _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))

theorem Full.r {e : Store P M} (a : Full e (.arr A B)) : Full e B :=
  fun _ h => a _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))

theorem full (m : GroundMap M) (Γ : Cx) (x : Var (types (bank m Γ)) A) :
    Full (values (bank m Γ)) A := by
  obtain ⟨⟨T,v⟩,u,rfl⟩ := List.mem_map.mp (var_mem x)
  obtain ⟨Y,w,z⟩ := List.mem_flatMap.mp (bank_mem.mp u)
  intro B b y
  exact named (bank_mem (m := m) (Γ := Γ) (v := y) |>.mpr (List.mem_flatMap.mpr ⟨Y,w,children_sub Y z B b⟩))

theorem assign (e : Store P M) (γ : Valuation (ctx M Γ))
    (h : ∀ A ∈ Γ, ∀ v : V M A, ∃ x : Var P A, e x = v) :
    ∃ ρ : Ren Γ P, pull e ρ = γ := by
  induction Γ with
  | nil =>
    refine ⟨(fun _ x => nomatch x),?_⟩
    funext _ x
    cases x
  | cons A Γ i =>
    obtain ⟨x,d⟩ := h A List.mem_cons_self (γ .vz)
    obtain ⟨ρ,w⟩ := i (fun _ y => γ (.vs y)) (fun _ u => h _ (List.mem_cons_of_mem _ u))
    refine ⟨push ρ x,?_⟩
    rw [pull_push,w,d]
    funext _ y
    cases y <;> rfl

end P15.Samples
