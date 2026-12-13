import P15.Coordinates

/-! Constructive finite extension for typed names with colours on
    subsets. The unique dominating member controls the colour.
    No choice or probability is required. -/
namespace P15.Colours
open Coordinates
variable {T C : Type} {k n : Nat}

abbrev Mark (k : Nat) := (Fin k × Sum Unit (Fin k)) → Bool
abbrev View (k : Nat) := Slots k → Bool
abbrev Paint (k : Nat) (C : Type) := (View k → Bool) → C
abbrev Info (k : Nat) (T C : Type) := T × Mark k × (Fin k → Mark k) × Paint k C
abbrev Vertex (k : Nat) (T C : Type) := Name (Info k T C) (Slots k)

def marks (k : Nat) : Listing (Mark k) :=
  ((finite k).prod (Listing.unit.sum (finite k))).arr bool
def views (k : Nat) : Listing (View k) := (slots k).arr bool
def info (k : Nat) (d : Listing T) (c : Listing C) : Listing (Info k T C) :=
  d.prod ((marks k).prod (((finite k).arr (marks k)).prod (((views k).arr bool).arr c)))
def vertices (k : Nat) (d : Listing T) (c : Listing C) : Listing (Vertex k T C) :=
  names (info k d c) (slots k)

def label (v : Vertex k T C) := v.1.2.1
def targets (v : Vertex k T C) := v.1.2.2.1
def Dominates (v w : Vertex k T C) :=
  (∃ i, targets v i = label w) ∧ ∀ i, targets w i ≠ label v

theorem asymmetric {v w : Vertex k T C} (h : Dominates v w) : ¬ Dominates w v := by
  obtain ⟨i,e⟩ := h.1
  exact fun a => a.2 i e

theorem fresh {v w : Vertex k T C} (h : Dominates v w) : v ≠ w := by
  intro e
  subst w
  exact asymmetric h h

def other (xs : Fin n → Vertex k T C) : Mark k
  | (i,s) =>
    if e : i.val < n then
      let x := xs ⟨i.val,e⟩
      match s with
      | .inl _ => !(label x (i,s))
      | .inr j => !(targets x j (i,s))
    else false

def aim (xs : Fin n → Vertex k T C) (i : Fin k) : Mark k :=
  if h : i.val < n then label (xs ⟨i.val,h⟩) else fun _ => false

theorem different (h : n ≤ k) (xs : Fin n → Vertex k T C) (i : Fin n) :
    other xs ≠ label (xs i) ∧ ∀ j, other xs ≠ targets (xs i) j := by
  constructor
  · intro e
    have q := congrFun e (i.castLE h,.inl ())
    simp [other,i.isLt] at q
  · intro j e
    have q := congrFun e (i.castLE h,.inr j)
    simp [other,i.isLt] at q

def image (ys : Fin n → View k) (mask : Fin n → Bool) (y : View k) : Bool :=
  letI := (views k).eq
  (List.finRange n).any (fun i => mask i && decide (ys i = y))

theorem projected (ys : Fin n → View k) (u : Function.Injective ys)
    (mask : Fin n → Bool) (i : Fin n) : image ys mask (ys i) = mask i := by
  letI := (views k).eq
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨j,_,w⟩ := List.any_eq_true.mp h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp w
    obtain rfl := u (of_decide_eq_true b)
    exact a
  · intro h
    exact List.any_eq_true.mpr ⟨i,List.mem_finRange i,
      Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true rfl⟩⟩

def colour (d : Listing T) (c : Listing C) (v : Vertex k T C)
    (xs : Fin n → Vertex k T C) (mask : Fin n → Bool) : C :=
  v.1.2.2.2 (image (fun i => view (info k d c) (slots k) v.2 (xs i)) mask)

theorem extend (d : Listing T) (c : Listing C) (h : n ≤ k)
    (xs : Fin n → Vertex k T C) (u : Function.Injective xs) (t : T)
    (f : (Fin n → Bool) → C) :
    ∃ v : Vertex k T C, v.1.1 = t ∧ (∀ i, Dominates v (xs i)) ∧
      ∀ mask, colour d c v xs mask = f mask := by
  obtain ⟨b,s⟩ := separate (info k d c) h xs u
  let ys := fun i => view (info k d c) (slots k) b (xs i)
  let paint : Paint k C := fun w => f (fun i => w (ys i))
  let v : Vertex k T C := ((t,other xs,aim xs,paint),b)
  refine ⟨v,rfl,?_,?_⟩
  · intro i
    constructor
    · exact ⟨i.castLE h,by change aim xs _ = _; simp [aim,i.isLt]⟩
    · intro j
      exact Ne.symm ((different h xs i).2 j)
  · intro mask
    exact congrArg f (funext (projected ys s mask))


def Controls (s : Vertex k T C → Prop) (v : Vertex k T C) :=
  s v ∧ ∀ w, s w → w ≠ v → Dominates v w

theorem unique {s : Vertex k T C → Prop} {v w : Vertex k T C}
    (d : Listing T) (c : Listing C) (a : Controls s v) (b : Controls s w) : v = w := by
  letI := (vertices k d c).eq
  by_cases h : v = w
  · exact h
  · exact False.elim (asymmetric (a.2 w b.1 (Ne.symm h)) (b.2 v a.1 h))

theorem image_iff (ys : Fin n → View k) (mask : Fin n → Bool) (y : View k) :
    image ys mask y = true ↔ ∃ i, mask i = true ∧ ys i = y := by
  letI := (views k).eq
  simp [image,List.mem_finRange]

theorem same_colour {m : Nat} (d : Listing T) (c : Listing C) (v : Vertex k T C)
    (xs : Fin n → Vertex k T C) (ys : Fin m → Vertex k T C)
    (p : Fin n → Bool) (q : Fin m → Bool)
    (h : ∀ w, (∃ i, p i = true ∧ xs i = w) ↔ ∃ j, q j = true ∧ ys j = w) :
    colour d c v xs p = colour d c v ys q := by
  apply congrArg v.1.2.2.2
  funext y
  apply Bool.eq_iff_iff.mpr
  rw [image_iff,image_iff]
  constructor
  · rintro ⟨i,a,b⟩
    obtain ⟨j,z,r⟩ := (h (xs i)).mp ⟨i,a,rfl⟩
    exact ⟨j,z,by rw [r]; exact b⟩
  · rintro ⟨j,a,b⟩
    obtain ⟨i,z,r⟩ := (h (ys j)).mpr ⟨j,a,rfl⟩
    exact ⟨i,z,by rw [r]; exact b⟩

end P15.Colours
