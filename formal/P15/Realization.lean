import P15.Samples

/-! Construct an ordinary finite valuation from compatible rows.
    Variables in a probe of a function's argument have strictly
    smaller types than the function. Iteration therefore stabilizes,
    even when the original calls were syntactically nested. -/
namespace P15.Samples
open Transfer
variable {P : Cx} {A B : Ty} {M : Assignment}

/-- A value compiled from rows, with a fallback for unspecified calls. -/
def build (m : GroundMap M) (e : Store P M) :
    (A : Ty) → List (Row P M A) → V M A → V M A
  | .arr A B, rs, f => fun v => build m e B (select m e A B rs v) (f v)
  | .atom _, rs, d | .zero, rs, d | .one, rs, d | .prod _ _, rs, d | .sum _ _, rs, d =>
    rs.headD d

theorem head_eq {α : Type} (rs : List α) (d : α)
    (h : ∀ x ∈ rs, ∀ y ∈ rs, x = y) (r : α) (u : r ∈ rs) : rs.headD d = r := by
  cases rs with
  | nil => cases u
  | cons a _ => exact h a List.mem_cons_self _ u

theorem serves_build (m : GroundMap M) (e : Store P M) (A : Ty)
    (rs : List (Row P M A)) (d : V M A) (h : Coherent P M A rs) :
    ∀ r ∈ rs, Serves e A r (build m e A rs d) := by
  induction A with
  | arr A B _ j =>
    rintro ⟨s,t⟩ u x a
    exact j _ (d x) (selected h) t (select_mem.mpr ⟨s,u,a⟩)
  | atom | zero | one | prod | sum => exact head_eq rs d h

def height : Ty → Nat
  | .arr A B => max (height A) (height B) + 1
  | _ => 0

def Below (n : Nat) (e g : Store P M) :=
  ∀ ⦃A⦄, height A < n → ∀ x : Var P A, e x = g x

variable {e g : Store P M} {n : Nat}

theorem read_eq (h : Below n e g) (A : Ty) (a : height A ≤ n)
    (v : V M A) (i : Tuple P A) : read e A v i = read g A v i := by
  induction A with
  | arr A B _ j =>
    rw [height] at a
    obtain ⟨x,xs⟩ := i
    rw [read,read,h (A := A) (by omega)]
    exact j (by omega) _ _
  | atom | zero | one | prod | sum => rfl

theorem select_eq (m : GroundMap M) (h : Below n e g) (a : height A ≤ n)
    (rs : List (Row P M (.arr A B))) (v : V M A) :
    select m e A B rs v = select m g A B rs v := by
  unfold select
  have b : (fun r : Row P M (.arr A B) => @decide _ (meetsDec m e A r.1 v)) =
      (fun r : Row P M (.arr A B) => @decide _ (meetsDec m g A r.1 v)) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro l
      have k := @of_decide_eq_true _ (meetsDec m e A r.1 v) l
      apply @decide_eq_true _ (meetsDec m g A r.1 v)
      intro i u
      exact (read_eq h A a v i.1).symm.trans (k i u)
    · intro l
      have k := @of_decide_eq_true _ (meetsDec m g A r.1 v) l
      apply @decide_eq_true _ (meetsDec m e A r.1 v)
      intro i u
      exact (read_eq h A a v i.1).trans (k i u)
  rw [b]

theorem build_eq (m : GroundMap M) (h : Below n e g) (A : Ty) (a : height A ≤ n)
    (rs : List (Row P M A)) (v : V M A) : build m e A rs v = build m g A rs v := by
  induction A with
  | arr A B _ j =>
    rw [height] at a
    funext x
    change build m e B (select m e A B rs x) (v x) = build m g B (select m g A B rs x) (v x)
    erw [select_eq m h (A := A) (B := B) (by omega) rs x]
    exact j (by omega) _ _
  | atom | zero | one | prod | sum => rfl

def step (m : GroundMap M) (R : Rules P M) (d e : Store P M) : Store P M :=
  fun A x => build m e A (R x) (d x)

def approx (m : GroundMap M) (R : Rules P M) (d : Store P M) : Nat → Store P M
  | 0 => d
  | n+1 => step m R d (approx m R d n)

theorem stable (m : GroundMap M) (R : Rules P M) (d : Store P M) (n : Nat) :
    Below n (approx m R d n) (approx m R d (n+1)) := by
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n j =>
    intro A h x
    exact build_eq m j A (Nat.le_of_lt_succ h) (R x) (d x)

def bound : Cx → Nat
  | [] => 0
  | A :: Γ => max (height A + 1) (bound Γ)

theorem smaller (x : Var P A) : height A < bound P := by
  induction x with
  | vz => rw [bound]; omega
  | vs _ j => rw [bound]; omega

def solve (m : GroundMap M) (R : Rules P M) (d : Store P M) : Store P M :=
  approx m R d (bound P)

theorem realize (m : GroundMap M) (R : Rules P M) (d : Store P M)
    (h : Valid R) : Realizes (solve m R d) R := by
  intro A x r u
  have k : solve m R d x = build m (solve m R d) A (R x) (d x) :=
    stable m R d (bound P) (smaller x) x
  rw [k]
  exact serves_build m _ _ _ _ (h x) r u

end P15.Samples
