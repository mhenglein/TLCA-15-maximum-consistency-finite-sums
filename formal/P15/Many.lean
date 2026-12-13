import P15.Pair

/-! One observer on a product. A row with 1 + n(n-1)/2 calls can
    require n distinct points, even though all queries use only data. -/
namespace P15.Many
open Tm Examples Probes

/-- n copies of the same atom, with a trailing unit. -/
def power : Nat → Ty
  | 0 => .one
  | n+1 => .prod X (power n)

variable {n : Nat} {Γ : Cx} {M : Assignment}

def tuple : (n : Nat) → (Fin n → Tm Γ X) → Tm Γ (power n)
  | 0, _ => star
  | n+1, v => pair (v 0) (tuple n (fun i => v i.succ))

def coord : (n : Nat) → Tm Γ (power n) → Fin n → Tm Γ X
  | 0, _, i => Fin.elim0 i
  | n+1, v, i => Fin.cases (fst v) (coord n (snd v)) i

abbrev Vec (M : Assignment) (n : Nat) := D ((power n).inst M)

def pack (M : Assignment) : (n : Nat) → (Fin n → D (M 0)) → Vec M n
  | 0, _ => ()
  | n+1, v => (v 0,pack M n (fun i => v i.succ))

def get (M : Assignment) : (n : Nat) → Vec M n → Fin n → D (M 0)
  | 0, _, i => Fin.elim0 i
  | n+1, v, i => Fin.cases v.1 (get M n v.2) i

theorem get_pack (M : Assignment) (n : Nat) (v : Fin n → D (M 0)) :
    get M n (pack M n v) = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrFun (ih (fun k => v k.succ)) j

theorem pack_get (M : Assignment) (n : Nat) (v : Vec M n) :
    pack M n (get M n v) = v := by
  induction n with
  | zero => change Unit at v; cases v; rfl
  | succ n ih =>
    change D (M 0) × Vec M n at v
    exact congrArg (Prod.mk v.1) (ih v.2)

theorem eval_tuple (g : Valuation (ctx M Γ)) (n : Nat) (v : Fin n → Tm Γ X) :
    ((tuple n v).inst M).eval g = pack M n (fun i => ((v i).inst M).eval g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (Prod.mk ((v 0).inst M |>.eval g)) (ih (fun k => v k.succ))

theorem eval_coord (g : Valuation (ctx M Γ)) (n : Nat) (v : Tm Γ (power n)) (i : Fin n) :
    ((coord n v i).inst M).eval g = get M n ((v.inst M).eval g) i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (snd v) j

/-- Every distinct pair of coordinates in increasing order. -/
def edges (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map (fun j => (i,j))

theorem edge_iff (i j : Fin n) : (i,j) ∈ edges n ↔ i < j := by
  simp [edges,List.mem_finRange]

def changeAt (v : Tm Γ (power n)) (i j : Fin n) :=
  tuple n (fun k => coord n v (if k = i then j else k))

def replaceAt (M : Assignment) (v : Vec M n) (i j : Fin n) : Vec M n :=
  pack M n (fun k => get M n v (if k = i then j else k))

theorem eval_change (g : Valuation (ctx M Γ)) (v : Tm Γ (power n)) (i j : Fin n) :
    ((changeAt v i j).inst M).eval g = replaceAt M ((v.inst M).eval g) i j := by
  unfold changeAt replaceAt
  rw [eval_tuple]
  exact congrArg (pack M n) (funext fun k => eval_coord g n v (if k = i then j else k))

def reject (v : Tm Γ (power n)) (f : Tm Γ (.arr (power n) two)) :
    List (Fin n × Fin n) → Tm Γ two
  | [] => yes
  | (i,j) :: es => iteTm (app f (changeAt v i j)) no (reject v f es)

theorem eval_reject (g : Valuation (ctx M Γ)) (v : Tm Γ (power n))
    (f : Tm Γ (.arr (power n) two)) (es : List (Fin n × Fin n)) :
    ((reject v f es).inst M).eval g ≠ run no ↔
    ∀ e ∈ es, (f.inst M).eval g (replaceAt M ((v.inst M).eval g) e.1 e.2) = run no := by
  induction es with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ e => (nomatch e)⟩
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    rw [List.forall_mem_cons, reject, eval_if]
    let b := (f.inst M).eval g (replaceAt M ((v.inst M).eval g) i j)
    have h : ((app f (changeAt v i j)).inst M).eval g = b :=
      congrArg ((f.inst M).eval g) (eval_change g v i j)
    rw [h]
    change Sum.elim (fun _ => run no) (fun _ => ((reject v f es).inst M).eval g) b ≠ run no ↔
      b = run no ∧ _
    change Sum Unit Unit at b
    cases b with
    | inl u => exact ⟨fun h => False.elim (h rfl),fun h => nomatch h.1⟩
    | inr u => cases u; exact ⟨fun h => ⟨rfl,ih.mp h⟩,fun k => ih.mpr k.2⟩

abbrev context (n : Nat) := [Ty.arr (power n) two, power n]
/-- Ask one fresh observer about the original tuple, then reject
    every tuple with coordinate i replaced by coordinate j for i < j. -/
def test (n : Nat) : Tm (context n) two :=
  let f : Tm (context n) (.arr (power n) two) := var .vz
  let v : Tm (context n) (power n) := var (.vs .vz)
  iteTm (app f v) (reject v f (edges n)) no

def success (M : Assignment) (v : Vec M n) (f : Vec M n → D two) : Prop :=
  f v ≠ run no ∧ ∀ e ∈ edges n, f (replaceAt M v e.1 e.2) = run no

theorem eval_test (g : Valuation (ctx M (context n))) :
    ((test n).inst M).eval g ≠ run no ↔ success M (n := n) (g (.vs .vz)) (g .vz) := by
  let v : Tm (context n) (power n) := var (.vs .vz)
  let f : Tm (context n) (.arr (power n) two) := var .vz
  have h := eval_reject (Γ := context n) (M := M) g v f (edges n)
  unfold test
  rw [eval_if]
  change Sum.elim (fun _ => ((reject v f (edges n)).inst M).eval g) (fun _ => run no)
    (g .vz (g (.vs .vz))) ≠ run no ↔ g .vz (g (.vs .vz)) ≠ run no ∧ _
  generalize g .vz (g (.vs .vz)) = b
  change Sum Unit Unit at b
  cases b with
  | inl u => exact ⟨fun k => ⟨fun e => (nomatch e),h.mp k⟩,fun k => h.mpr k.2⟩
  | inr u => cases u; exact ⟨fun k => False.elim (k rfl),fun k => False.elim (k.1 rfl)⟩

theorem success.injective {v : Vec M n} {f : Vec M n → D two} (h : success M v f) :
    Function.Injective (get M n v) := by
  have d (i j : Fin n) (lt : i < j) (eq : get M n v i = get M n v j) : False := by
    have a : replaceAt M v i j = v := by
      refine Eq.trans (congrArg (pack M n) ?_) (pack_get M n v)
      funext k
      by_cases e : k = i
      · subst k; rw [if_pos rfl]; exact eq.symm
      · rw [if_neg e]
    exact h.1 ((congrArg f a).symm.trans (h.2 (i,j) ((edge_iff i j).mpr lt)))
  intro i j e
  by_cases u : i = j
  · exact u
  rcases Fin.lt_or_lt_of_ne u with p | p
  · exact False.elim (d i j p e)
  · exact False.elim (d j i p e.symm)

def mark (m : GroundMap M) (v : Vec M n) : Vec M n → D two :=
  letI := (present _ (m.ty (power n))).values.eq
  fun w => if w = v then run yes else run no

theorem mark_success (m : GroundMap M) (v : Vec M n) (h : Function.Injective (get M n v)) :
    success M v (mark m v) := by
  constructor
  · unfold mark
    rw [if_pos rfl]
    intro e; cases e
  · rintro ⟨i,j⟩ e
    unfold mark
    apply if_neg
    intro a
    have k := congrArg (fun w => get M n w i) a
    change get M n (replaceAt M v i j) i = get M n v i at k
    rw [replaceAt,get_pack,if_pos rfl] at k
    exact (Fin.ne_of_lt ((edge_iff i j).mp e)) (h k.symm)

def env (m : GroundMap M) (v : Vec M n) : Valuation (ctx M (context n)) :=
  Env.push (A := (Ty.arr (power n) two).inst M)
    (Env.push (A := (power n).inst M) .nil v) (mark m v)

theorem detects (m : GroundMap M) (c : Fin n → D (M 0)) (h : Function.Injective c) :
    ((test n).inst M).eval (env m (pack M n c)) ≠ run no := by
  apply (eval_test (n := n) (M := M) _).mpr
  exact mark_success m (pack M n c) (by rw [get_pack]; exact h)

/-- The program differs from constant right somewhere in a ground
    model exactly when the atom contains n distinct points. -/
theorem detects_iff (m : GroundMap M) (n : Nat) :
    (∃ g : Valuation (ctx M (context n)), ((test n).inst M).eval g ≠ run no) ↔
    ∃ c : Fin n → D (M 0), Function.Injective c := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨_,((eval_test (n := n) (M := M) g).mp h).injective⟩
  · rintro ⟨c,h⟩
    exact ⟨_,detects m c h⟩

/-- A sum of n units, with explicit inverse maps to and from Fin n. -/
def size : Nat → Ty
  | 0 => .zero
  | n+1 => .sum .one (size n)

def model (n : Nat) : Assignment := fun _ => size n

theorem model_ground (n : Nat) : GroundMap (model n) := by
  intro _
  unfold model
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial,ih⟩

def code : (n : Nat) → Fin n → D (size n)
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases (Sum.inl ()) (fun j => Sum.inr (code n j)) i

def index : (n : Nat) → D (size n) → Fin n
  | 0, x => Empty.elim x
  | n+1, x => Sum.elim (fun _ => 0) (fun y => (index n y).succ) x

theorem index_code (n : Nat) (i : Fin n) : index n (code n i) = i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Fin.succ (ih j)

theorem code_index (n : Nat) (x : D (size n)) : code n (index n x) = x := by
  induction n with
  | zero => exact Empty.elim x
  | succ n ih =>
    change Sum Unit (D (size n)) at x
    cases x with
    | inl u => cases u; rfl
    | inr y => exact congrArg (Sum.inr (α := Unit)) (ih y)

theorem code_inj (n : Nat) : Function.Injective (code n) := by
  intro i j e
  exact (index_code n i).symm.trans ((congrArg (index n) e).trans (index_code n j))

def witness (n : Nat) : Separator (model n) (test n) no :=
  let m := model_ground n
  let g := env m (pack (model n) n (code n))
  let d := separate (m.cx (context n)) (m.ty two) ((test n).inst (model n))
    ((no (Γ := context n)).inst (model n)) g (detects m (code n) (code_inj n))
  ⟨d.val,d.property.1,d.property.2⟩

theorem distinct (n : Nat) : ¬ BetaEta (test n) no :=
  (witness n).refute (model_ground n)

/-- Remove a given occurrence directly, without choosing equality on α. -/
theorem drop_one {α : Type} {l : List α} {x : α} (e : x ∈ l) :
    ∃ d : List α, l.length = d.length + 1 ∧ ∀ y ∈ l, y ≠ x → y ∈ d := by
  induction e with
  | head l =>
    exact ⟨l,rfl,fun _ h ne => (List.mem_cons.mp h).resolve_left ne⟩
  | tail a _ ih =>
    obtain ⟨d,len,keep⟩ := ih
    refine ⟨a :: d, congrArg Nat.succ len, ?_⟩
    intro y h ne
    rcases List.mem_cons.mp h with rfl | k
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (keep y k ne)

theorem length_bound {α : Type} (l : List α) {c : Fin n → α}
    (h : Function.Injective c) (covers : ∀ i, c i ∈ l) : n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨d,len,keep⟩ := drop_one (covers 0)
    rw [len]
    apply Nat.succ_le_succ
    exact ih d (c := fun j => c j.succ) (fun _ _ e => Fin.succ_inj.mp (h e))
      (fun i => keep _ (covers i.succ) (fun u => Fin.succ_ne_zero i (h u)))

theorem too_small {k : Nat} (lt : k < n)
    (encode : D (M 0) → Fin k) (inj : Function.Injective encode) :
    Agree emptyAtoms ((test n).inst M) ((no (Γ := context n)).inst M) := by
  intro g
  change ((test n).inst M).eval g = run no
  have tag : ∀ v : D two, v = run no ∨ v ≠ run no := by
    intro v
    change Sum Unit Unit at v
    cases v with
    | inl _ => exact .inr (fun h => nomatch h)
    | inr u => cases u; exact .inl rfl
  rcases tag (((test n).inst M).eval g) with e | e
  · exact e
  have a := ((eval_test (M := M) (n := n) g).mp e).injective
  have b := length_bound (List.finRange k) (inj.comp a) (fun _ => List.mem_finRange _)
  rw [List.length_finRange] at b
  exact False.elim ((Nat.not_le.mpr lt) b)

/-- Even with only one observer, the atom size cannot be bounded uniformly. -/
theorem unbounded (k : Nat) :
    ¬ BetaEta (test (k+1)) no ∧
      ∀ M (encode : D (M 0) → Fin k), Function.Injective encode →
        Agree emptyAtoms ((test (k+1)).inst M) ((no (Γ := context (k+1))).inst M) :=
  ⟨distinct _,fun _ encode inj => too_small (Nat.lt_succ_self k) encode inj⟩

theorem bitsMissThree : AtBits (test 3) no := by
  apply too_small (M := bits) (k := 2) (by decide)
    (fun x => Sum.elim (fun _ => 0) (fun _ => 1) x)
  intro a b e
  change Sum Unit Unit at a b
  cases a <;> cases b <;> cases e <;> rfl

end P15.Many
