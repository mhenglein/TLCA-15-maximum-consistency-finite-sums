import P15.KeyTower

/-! Iterate the rank embeddings. A key that lifts from two
    possibly different ranks and sets of names lifts from the
    intersection at the smaller rank. This applies to tables too. -/
namespace P15.Diagrams

structure Tower where
  level : Nat → Family
  next : ∀ n, Link (level n) (level (n+1))

def keyTower (b : Ty) : Tower :=
  ⟨fun n => keys n b,fun n => step n b⟩

def tableTower (A : Ty) : Tower :=
  ⟨fun n => table (keys n) A,fun n => tableMap (step n) A⟩

namespace Tower
variable (P : Tower) {r s n : Nat} {I L R U S T : World}

def climb : ∀ (n : Nat), r ≤ n → Link (P.level r) (P.level n)
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ Link.id _
  | n+1, h =>
    if e : r = n+1 then e ▸ Link.id _
    else (climb n (Nat.le_of_lt_succ ((Nat.lt_or_eq_of_le h).resolve_right e))).seq (P.next n)

theorem self (r : Nat) : P.climb r (Nat.le_refl r) = Link.id _ := by
  cases r with
  | zero => rfl
  | succ n => rw [climb,dif_pos rfl]

theorem climb_succ (h : r ≤ n) :
    P.climb (n+1) (Nat.le.step h) = (P.climb n h).seq (P.next n) := by
  rw [climb,dif_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h))]

theorem compose (h : r ≤ s) (k : s ≤ n) (S : World) (x : (P.level r).Obj S) :
    (P.climb n (Nat.le_trans h k)).app S x =
      (P.climb n k).app S ((P.climb s h).app S x) := by
  induction k with
  | refl => rw [P.self]; rfl
  | @step m k ih =>
    rw [P.climb_succ (Nat.le_trans h k),P.climb_succ k]
    exact congrArg ((P.next m).app S) ih

def up (h : r ≤ n) (f : Map S T) (x : (P.level r).Obj S) : (P.level n).Obj T :=
  (P.climb n h).app T ((P.level r).up f x)

theorem up_inj (h : r ≤ n) (f : Map S T) : Function.Injective (P.up h f) :=
  fun _ _ e => (P.level r).inj f ((P.climb n h).inj T e)

theorem up_self (x : (P.level r).Obj S) : P.up (Nat.le_refl r) (Map.id S) x = x := by
  rw [up,P.self,(P.level r).id]
  rfl

theorem up_seq (h : r ≤ s) (k : s ≤ n) (f : Map S T) (g : Map T U) (x : (P.level r).Obj S) :
    P.up (Nat.le_trans h k) (f.seq g) x = P.up k g (P.up h f x) := by
  rw [up,up,up,P.compose h k,(P.level r).seq,(P.climb s h).natural]

variable {a : Map I L} {b : Map I R} {c : Map L U} {d : Map R U}

theorem ordered (h : r ≤ s) (k : s ≤ n) (sq : Square a b c d) :
    Shared (P.up (Nat.le_refl r) a) (P.up h b)
      (P.up (Nat.le_trans h k) c) (P.up k d) := by
  intro l u e
  rw [up,up,P.compose h k] at e
  obtain ⟨m,t,v⟩ := (P.climb s h).common d _ u ((P.climb n k).inj U e)
  obtain ⟨x,p,q⟩ := (P.level r).common sq l m t.symm
  refine ⟨x,?_,?_⟩
  · rw [up,P.self,p]; rfl
  · rw [up,q,v]

theorem mixed (h : r ≤ n) (k : s ≤ n) (sq : Square a b c d) :
    Shared (P.up (Nat.min_le_left r s) a) (P.up (Nat.min_le_right r s) b)
      (P.up h c) (P.up k d) := by
  suffices ∀ i, i = min r s → ∀ (u : i ≤ r) (v : i ≤ s),
      Shared (P.up u a) (P.up v b) (P.up h c) (P.up k d) from this _ rfl (Nat.min_le_left r s) (Nat.min_le_right r s)
  intro i hi u v
  rcases Nat.le_total r s with t|t
  · have e := hi.trans (Nat.min_eq_left t)
    cases e
    exact P.ordered t k sq
  · have other : Square b a d c :=
      ⟨sq.commute.symm,fun x y e => (sq.common y x e.symm).imp
        (fun _ v => And.symm v)⟩
    have e := hi.trans (Nat.min_eq_right t)
    cases e
    exact fun x y e => (P.ordered t h other y x e.symm).imp (fun _ v => And.symm v)

end Tower
end P15.Diagrams
