import P15.Probes

/-!
A local derivation certificate for the two four-query trees in Scherer
Figures 5-7. Only positive atoms, no negative atoms. Variable names in the
four queries are represented by their unique head types. The case tree
always splits the next result in order. Unit payloads are never used.
This is a fragment, not a formalization of the whole focusing algorithm.
-/
namespace P15.Focused
open Probes

inductive F where
  | atom (which : Bool)
  | zero | one
  | arr (a b : F)
  | prod (a b : F)
  | sum (a b : F)
  | up (n : F)
  | down (p : F)
  deriving DecidableEq

open F
abbrev U := up one
abbrev Bit := sum U U
abbrev Arg (i : Bool) := arr (atom i) (down Bit)
abbrev Ask (i : Bool) := arr (up (Arg i)) (down Bit)
abbrev blocker := arr (atom true) (arr (atom false) (down zero))
abbrev base := [Ask true, Ask false, blocker, one]
abbrev units := [one,one,one,one]

def shift : F → F
  | atom i => atom i
  | n => up n

/- An overestimate of all possible negative neutral types. In particular
   any argument at a shifted or compound positive type is allowed. At a
   positive atom Figure 5 requires a variable of that atomic type. -/
def available (Γ : List F) : F → Prop
  | atom i => atom i ∈ Γ
  | _ => True

inductive Spine (Γ : List F) : F → Prop where
  | hyp : n ∈ Γ → Spine Γ n
  | app : Spine Γ (arr p n) → available Γ p → Spine Γ n
  | fst : Spine Γ (prod n m) → Spine Γ n
  | snd : Spine Γ (prod n m) → Spine Γ m

inductive Strong (Γ : List F) : F → Prop where
  | var : n ∈ Γ → Strong Γ (up n)
  | left : Strong Γ a → Strong Γ (sum a b)

def Safe (Γ : List F) : Prop :=
  one ∈ Γ ∧ (atom true ∈ Γ → atom false ∈ Γ → False) ∧
  ∀ n ∈ Γ, n ∈ base ∨ n = atom true ∨ n = atom false

theorem shape {Γ : List F} (s : Safe Γ) {n : F} (p : Spine Γ n) :
    n ∈ base ∨ n = atom true ∨ n = atom false ∨ n = down Bit ∨
      (n = arr (atom false) (down zero) ∧ atom true ∈ Γ) := by
  induction p with
  | hyp h =>
    rcases s.2.2 _ h with k | k | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr (.inl k))
  | app _ a ih =>
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at ih
    rcases ih with (h|h|h|h)|h|h|h|⟨h,b⟩ <;> cases h
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr ⟨rfl,a⟩)))
    · exact False.elim (s.2.1 b a)
  | fst _ ih | snd _ ih =>
    simp [base, Ask, blocker] at ih

theorem valid {Γ : List F} (s : Safe Γ) (p : F) (h : Spine Γ (down p)) : Strong Γ p := by
  have k := shape s h
  simp [base, Ask, blocker] at k
  subst p
  exact .left (.var s.1)

theorem rootSafe : Safe base := by
  refine ⟨by simp [base], ?_, fun _ h => .inl h⟩
  simp [base, Ask, blocker]

theorem argSafe (i : Bool) : Safe (base ++ [atom i]) := by
  refine ⟨List.mem_append_left _ rootSafe.1, ?_, ?_⟩
  · cases i <;> simp [base, Ask, blocker]
  · intro n h
    rcases List.mem_append.mp h with e | e
    · exact .inl e
    · have q := List.mem_singleton.mp e
      subst n
      cases i <;> simp

theorem leafSafe : Safe (base ++ units) := by
  refine ⟨List.mem_append_left _ rootSafe.1, ?_, ?_⟩
  · simp [base, units, Ask, blocker]
  · intro n h
    rcases List.mem_append.mp h with e | e
    · exact .inl e
    · simp [units] at e
      subst n
      exact .inl rootSafe.1

inductive Expr where
  | var (n : F)
  | call (f x : Expr)
  | lam (x : Expr)
  | unit
  | inj (tag : Bool) (x : Expr)
  | bind (xs : List Expr) (body : Expr)
  | branch (l r : Expr)

def lit (b : Bool) : Expr := .inj b .unit
def constant (b : Bool) : Expr := .lam (.bind [] (lit b))
def query (i b : Bool) : Expr := .call (.var (Ask i)) (constant b)
def queries := [query true true, query true false, query false true, query false false]

/-- At the sites used here, the preferred list is a subset of the eligible
    neutrals. Outside these sites restrict the list to eligible entries,
    then cover any other required formula as in Figure 7. -/
def preferred (Γ : List F) := if Γ = base then queries else []

def fresh (Δ : List F) : Expr → Prop
  | .call (.var n) _ => n ∈ Δ
  | _ => False

inductive Phase where
  | invN (n : F)
  | invQ (q : F)
  | sat (p : F)
  | pos (p : F)
  | neg (n : F)

/-- Specialized introduction rules. 'select' verifies a stronger condition
    than SELECT-SPEC at each use. All possible result types are retrievable.
    Each chosen query is checked in the full former context. -/
inductive J : List F → List F → Phase → Expr → Prop where
  | unit : J Γ [] (.invN one) .unit
  | lam : J Γ [p] (.invN n) t → J Γ [] (.invN (arr p n)) (.lam t)
  | branch :
      J Γ (Δ ++ [U]) (.invQ Bit) l → J Γ (Δ ++ [U]) (.invQ Bit) r →
      J Γ (Bit :: Δ) (.invQ Bit) (.branch l r)
  | toN : J Γ Δ (.sat p) t → J Γ (Δ.map shift) (.invN (down p)) t
  | toQ : J Γ Δ (.sat p) t → J Γ (Δ.map shift) (.invQ p) t
  | select :
      (∀ p, Spine (Γ ++ Δ) (down p) → Strong (Γ ++ Δ) p) →
      (∀ n ∈ preferred (Γ ++ Δ), J (Γ ++ Δ) [] (.neg (down Bit)) n) →
      (∀ n ∈ preferred (Γ ++ Δ), fresh Δ n) →
      J (Γ ++ Δ) ((preferred (Γ ++ Δ)).map fun _ => Bit) (.invQ Bit) body →
      J Γ Δ (.sat Bit) (.bind (preferred (Γ ++ Δ)) body)
  | done : J Γ [] (.pos p) t → J Γ [] (.sat p) t
  | embed : J Γ [] (.invN n) t → J Γ [] (.pos (up n)) t
  | inj : J Γ [] (.pos U) t → J Γ [] (.pos Bit) (.inj b t)
  | var : n ∈ Γ → J Γ [] (.neg n) (.var n)
  | call : J Γ [] (.neg (arr p n)) f → J Γ [] (.pos p) x → J Γ [] (.neg n) (.call f x)

theorem literal (Γ : List F) (b : Bool) : J Γ [] (.invQ Bit) (lit b) :=
  J.toQ (Δ := []) (.done (.inj (.embed .unit)))

theorem noMore (Δ : List F) (s : Safe (base ++ Δ)) (e : preferred (base ++ Δ) = [])
    (b : Bool) : J base Δ (.sat Bit) (.bind [] (lit b)) := by
  have k := J.select (Γ := base) (Δ := Δ) (body := lit b) (valid s)
    (by rw [e]; intro n h; cases h) (by rw [e]; intro n h; cases h) (by rw [e]; exact literal _ _)
  rw [e] at k
  exact k

theorem query_ok (i b : Bool) :
    J base [] (.neg (down Bit)) (query i b) ∧ fresh base (query i b) := by
  have h : Ask i ∈ base := by cases i <;> simp [base]
  refine ⟨.call (.var h) (.embed (.lam ?_)), h⟩
  exact J.toN (Δ := [atom i]) (noMore _ (argSafe i) (by rfl) b)

def body (r : Table4) : Expr :=
  let fourth i j k := Expr.branch (.bind [] (lit (r i j k true))) (.bind [] (lit (r i j k false)))
  let third i j := Expr.branch (fourth i j true) (fourth i j false)
  let second i := Expr.branch (third i true) (third i false)
  .branch (second true) (second false)

theorem body_ok (r : Table4) :
    J base [Bit,Bit,Bit,Bit] (.invQ Bit) (body r) := by
  have leaf (b : Bool) : J base [U,U,U,U] (.invQ Bit) (.bind [] (lit b)) :=
    J.toQ (Δ := units) (noMore _ leafSafe (by rfl) b)
  unfold body
  dsimp only
  apply J.branch <;> apply J.branch <;> apply J.branch <;> apply J.branch <;> apply leaf

def saturated (r : Table4) : Expr := .bind queries (body r)

theorem certificate (r : Table4) : J [] (base.map shift) (.invN (down Bit)) (saturated r) := by
  apply J.toN (Δ := base)
  have chosen (n : Expr) (h : n ∈ preferred ([] ++ base)) :
      J base [] (.neg (down Bit)) n ∧ fresh base n := by
    change n ∈ queries at h
    simp only [queries, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> subst n <;> apply query_ok
  exact J.select (Γ := []) (Δ := base) (body := body r) (valid rootSafe)
    (fun n h => (chosen n h).1) (fun n h => (chosen n h).2) (body_ok r)

end P15.Focused
