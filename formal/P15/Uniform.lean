import P15.Transfer

/-! Only two sizes are needed *per model*: empty and one common
    nonempty size. The nonempty size can grow with the disagreement. -/
namespace P15.Transfer
open Support
variable {Γ : Cx} {A K : Ty} {M N : Assignment} {xs : List Nat}

def pack (M : Assignment) : List Nat → Ty
  | [] => .one
  | i :: is => .sum (M i) (pack M is)

theorem packGround (m : GroundMap M) (xs : List Nat) : (pack M xs).ground := by
  induction xs with
  | nil => trivial
  | cons i _ h => exact ⟨m i,h⟩

def spare (M : Assignment) : (xs : List Nat) → D (pack M xs)
  | [] => ()
  | _ :: is => .inr (spare M is)

structure Section (A B : Ty) where
  up : D A → D B
  down : D B → D A
  back : ∀ x, down (up x) = x

def embed (M : Assignment) (i : Nat) (d : D (M i)) :
    (xs : List Nat) → i ∈ xs → Section (M i) (pack M xs)
  | [], h => False.elim (by cases h)
  | j :: is, h =>
    if e : i = j then by
      subst j
      exact ⟨Sum.inl, Sum.elim id (fun _ => d), fun _ => rfl⟩
    else
      let a := embed M i d is ((List.mem_cons.mp h).resolve_left e)
      ⟨fun x => .inr (a.up x),Sum.elim (fun _ => d) a.down,a.back⟩

def expand (M : Assignment) (m : GroundMap M) (xs : List Nat) : Assignment := fun i =>
  match (present (M i) (m i)).values.pointOrEmpty with
  | .inl _ => pack M xs
  | .inr _ => .zero

theorem size (m : GroundMap M) (xs : List Nat) :
    Allowed (fun _ => pack M xs) (expand M m xs) := by
  intro i
  unfold expand
  split
  · exact .inl rfl
  · exact .inr rfl

theorem expandGround (m : GroundMap M) (xs : List Nat) : GroundMap (expand M m xs) := by
  intro i
  rcases size m xs i with h | h
  · rw [h]; exact packGround m xs
  · rw [h]; trivial

def resize (m : GroundMap M) (xs : List Nat) (i : Nat) (h : i ∈ xs) :
    Section (M i) (expand M m xs i) := by
  unfold expand
  split
  · rename_i d _
    exact embed M i d xs h
  · rename_i z _
    exact ⟨z,Empty.elim,fun x => Empty.elim (z x)⟩

def graph (m : GroundMap M) (xs : List Nat) : Relations M (expand M m xs) :=
  fun i x y => ∃ h : i ∈ xs, (resize m xs i h).up x = y

def graphLift (m : GroundMap M) (xs : List Nat) (i : Nat) (h : i ∈ xs) :
    Lift (graph m xs i) :=
  let a := resize m xs i h
  ⟨a.up,a.down,fun _ => ⟨h,rfl⟩,by
    intro x y e
    obtain ⟨_,rfl⟩ := e
    exact a.back x⟩

def Uniform : Rel := fun {_ _} s t =>
  ∀ K, K.ground → D K → ∀ N, Allowed (fun _ => K) N →
    Agree emptyAtoms (s.inst N) (t.inst N)

theorem uniform_iff {s t : Tm Γ A} : Uniform s t ↔ FiniteEq s t := by
  constructor
  · intro h M m
    let xs := Γ.flatMap names ++ names A
    exact transfer (graph m xs) s t (graphLift m xs)
      (h _ (packGround m xs) (spare M xs) _ (size m xs))
  · intro h K k _ N n
    apply h N
    intro i
    rcases n i with e | e
    · rw [e]; exact k
    · rw [e]; trivial

theorem uniform_maximum : Maximum Uniform := by
  have same : Uniform = FiniteEq := by
    funext _ _ x y
    exact propext uniform_iff
  rw [same]
  exact finite_maximum

def UniformSigned : Prop :=
  ∀ ⦃Γ A⦄ ⦃s t : Tm Γ A⦄, SignedInterface Γ A → Uniform s t → BetaEta s t

theorem maximum_iff_support : Maximum BetaEta ↔ AtomCase ∧ UniformSigned := by
  rw [maximum_iff_split]
  apply and_congr_right
  intro _
  exact ⟨fun h _ _ _ _ a f => h a (finite_iff_instances.mp (uniform_iff.mp f)),
    fun h _ _ _ _ a f => h a (uniform_iff.mpr (finite_iff_instances.mpr f))⟩

end P15.Transfer
