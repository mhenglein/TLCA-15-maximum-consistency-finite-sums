import P15.Descent

/-! A record that can distinguish any bounded set of other records.
    Each slot selects a single binary test of another record.
    A feature can inspect the data or any bit of the selector itself. -/
namespace P15.Coordinates
variable {D J : Type}

abbrev Digit := Bool × Bool
abbrev Code (D J : Type) := Sum D (Sum J Digit)
abbrev Index (D J : Type) := Sum Digit (Code D J × Bool)
abbrev Bits (D J : Type) := Index D J → Bool
abbrev Name (D J : Type) := D × (J → Bits D J)
abbrev Feature (D J : Type) := Sum D (J × Index D J)

def bool : Listing Bool := ⟨[true,false],by intro b; cases b <;> simp,inferInstance⟩
def digit : Listing Digit := bool.prod bool
def codes (d : Listing D) (j : Listing J) : Listing (Code D J) := d.sum (j.sum digit)
def indices (d : Listing D) (j : Listing J) : Listing (Index D J) :=
  digit.sum ((codes d j).prod bool)
def bits (d : Listing D) (j : Listing J) : Listing (Bits D J) := (indices d j).arr bool
def names (d : Listing D) (j : Listing J) : Listing (Name D J) := d.prod (j.arr (bits d j))
def features (d : Listing D) (j : Listing J) : Listing (Feature D J) :=
  d.sum (j.prod (indices d j))

def parts : Feature D J → Digit × Code D J × Code D J
  | .inl d => ((false,false),.inl d,.inl d)
  | .inr (j,.inl a) => ((false,true),.inr (.inl j),.inr (.inr a))
  | .inr (j,.inr (c,b)) => ((true,b),.inr (.inl j),c)

theorem parts_inj : Function.Injective (parts (D := D) (J := J)) := by
  rintro (d | ⟨j,a | ⟨c,b⟩⟩) (d' | ⟨j',a' | ⟨c',b'⟩⟩) e <;>
    simp [parts] at e ⊢
  · exact e
  · exact e
  · exact ⟨e.2.1,e.2.2,e.1⟩

def encode (d : Listing D) (j : Listing J) (f : Feature D J) : Bits D J :=
  letI := (codes d j).eq
  fun i => match i with
    | .inl a => decide ((parts f).1 = a)
    | .inr (c,false) => decide ((parts f).2.1 = c)
    | .inr (c,true) => decide ((parts f).2.2 = c)

theorem encode_inj (d : Listing D) (j : Listing J) : Function.Injective (encode d j) := by
  intro f g h
  apply parts_inj
  have p := congrFun h (.inl (parts g).1)
  have q := congrFun h (.inr ((parts g).2.1,false))
  have r := congrFun h (.inr ((parts g).2.2,true))
  letI := (codes d j).eq
  simp [encode] at p q r
  exact Prod.ext p (Prod.ext q r)

def inspect (d : Listing D) (v : Name D J) : Feature D J → Bool
  | .inl a => @decide _ (d.eq v.1 a)
  | .inr (j,i) => v.2 j i

def read (d : Listing D) (j : Listing J) (b : Bits D J) (v : Name D J) :=
  (features d j).elems.any (fun f => @decide _ ((bits d j).eq (encode d j f) b) && inspect d v f)

theorem read_encode (d : Listing D) (j : Listing J) (f : Feature D J) (v : Name D J) :
    read d j (encode d j f) v = inspect d v f := by
  letI := (bits d j).eq
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨g,_,u⟩ := List.any_eq_true.mp h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp u
    have e := encode_inj d j (of_decide_eq_true a)
    exact e ▸ b
  · intro h
    exact List.any_eq_true.mpr ⟨f,(features d j).covers f,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,h⟩⟩


theorem discrete (d : Listing D) (v w : Name D J)
    (h : ∀ f, inspect d v f = inspect d w f) : v = w := by
  apply Prod.ext
  · letI := d.eq
    have a := h (.inl w.1)
    simp [inspect] at a
    exact a
  · funext j i
    exact h (.inr (j,i))

theorem distinguish (d : Listing D) (j : Listing J) (v w : Name D J)
    (ne : v ≠ w) : ∃ f, inspect d v f ≠ inspect d w f := by
  let l := features d j
  have search (xs : List (Feature D J)) :
      (∀ f ∈ xs, inspect d v f = inspect d w f) ∨
      ∃ f, inspect d v f ≠ inspect d w f := by
    induction xs with
    | nil => exact .inl (by intro _ u; cases u)
    | cons x xs k =>
      by_cases h : inspect d v x = inspect d w x
      · exact k.imp_left (fun a => List.forall_mem_cons.mpr ⟨h,a⟩)
      · exact .inr ⟨x,h⟩
  rcases search l.elems with h | a
  · exact False.elim (ne (discrete d v w (fun f => h _ (l.covers f))))
  · exact a

def finite (n : Nat) : Listing (Fin n) :=
  ⟨List.finRange n,List.mem_finRange,inferInstance⟩

abbrev Slots (n : Nat) := Fin n × Fin n
def slots (n : Nat) := (finite n).prod (finite n)

def view (d : Listing D) (j : Listing J) (b : J → Bits D J)
    (x : Name D J) : J → Bool := fun s => read d j (b s) x

theorem separate (d : Listing D) {n k : Nat} (h : n ≤ k)
    (xs : Fin n → Name D (Slots k)) (u : Function.Injective xs) :
    ∃ b, Function.Injective (fun i => view d (slots k) b (xs i)) := by
  let Rel := fun (p : Slots k) (b : Bits D (Slots k)) =>
    ∀ (i j : Fin n), p = (i.castLE h,j.castLE h) → i ≠ j →
      read d (slots k) b (xs i) ≠ read d (slots k) b (xs j)
  have g (p : Slots k) : ∃ b, Rel p b := by
    by_cases c : p.1.val < n ∧ p.2.val < n ∧ p.1.val ≠ p.2.val
    · let i : Fin n := ⟨_,c.1⟩
      let j : Fin n := ⟨_,c.2.1⟩
      have ne : xs i ≠ xs j := fun eq => c.2.2 (congrArg (@Fin.val n) (u eq))
      obtain ⟨f,l⟩ := distinguish d (slots k) _ _ ne
      refine ⟨encode d (slots k) f,?_⟩
      intro x y e _
      have a : i = x := Fin.ext (congrArg (fun w : Slots k => w.1.val) e)
      have b : j = y := Fin.ext (congrArg (fun w : Slots k => w.2.val) e)
      rw [read_encode,read_encode,← a,← b]
      exact l
    · refine ⟨fun _ => false,?_⟩
      intro x y e ne
      subst p
      exact False.elim (c ⟨x.isLt,y.isLt,fun q => ne (Fin.ext q)⟩)
  obtain ⟨b,q⟩ := Descent.gather (slots k) (Y := fun _ => Bits D (Slots k)) Rel g
  refine ⟨b,?_⟩
  intro x y e
  by_cases a : x = y
  · exact a
  · exact False.elim (q _ x y rfl a (congrFun e (x.castLE h,y.castLE h)))

end P15.Coordinates
