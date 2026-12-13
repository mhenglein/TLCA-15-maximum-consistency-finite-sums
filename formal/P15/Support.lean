import P15.Ground

/-!
A repair for one consistency step. Decide the atoms of a context in both
directions, eliminating a failed pair of branches by implication. This is a
truth-table argument under double negation. It does not assert that a given
list of tests has jointly realizable results.
-/
namespace P15.Support
open Tm

abbrev neg (A : Ty) := Ty.arr A .zero
abbrev Signed (Γ : Cx) (A : Ty) (V : Type) :=
  Sum (Tm Γ A × V) (Tm Γ (neg A) × (V → Empty))

variable {Γ Δ : Cx} {A B : Ty} {V W : Type}

def both : Signed Γ A V → Signed Γ B W → Signed Γ (.prod A B) (V × W)
  | .inl (s,x), .inl (t,y) => .inl (pair s t, (x,y))
  | .inr (s,n), _ => .inr (lam (app s.wk (fst (var .vz))), fun p => n p.1)
  | _, .inr (t,n) => .inr (lam (app t.wk (snd (var .vz))), fun p => n p.2)

def either : Signed Γ A V → Signed Γ B W → Signed Γ (.sum A B) (Sum V W)
  | .inl (s,x), _ => .inl (left s, .inl x)
  | _, .inl (t,y) => .inl (right t, .inr y)
  | .inr (s,n), .inr (t,m) =>
    .inr (lam (split (var .vz) (app s.wk.wk (var .vz)) (app t.wk.wk (var .vz))), Sum.elim n m)

def implies : Signed Γ A V → Signed Γ B W → Signed Γ (.arr A B) (V → W)
  | .inr (s,n), _ => .inl (lam (abort (app s.wk (var .vz))), fun x => Empty.elim (n x))
  | _, .inl (t,y) => .inl (lam t.wk, fun _ => y)
  | .inl (s,x), .inr (t,m) => .inr (lam (app t.wk (app (var .vz) s.wk)), fun f => m (f x))

def names : Ty → List Nat
  | .zero | .one => []
  | .atom i => [i]
  | .prod A B | .sum A B | .arr A B => names A ++ names B

abbrev Basis (Δ : Cx) (M : Assignment) (xs : List Nat) :=
  ∀ i, i ∈ xs → Signed Δ (.atom i) (D (M i))

def signs (Δ : Cx) (M : Assignment) :
    (A : Ty) → Basis Δ M (names A) → Signed Δ A (D (A.inst M))
  | .atom i, b => b i List.mem_cons_self
  | .zero, _ => .inr (lam (var .vz), fun e => e)
  | .one, _ => .inl (star, ())
  | .prod A B, h => both (signs Δ M A (fun i e => h i (List.mem_append_left _ e)))
      (signs Δ M B (fun i e => h i (List.mem_append_right _ e)))
  | .sum A B, h => either (signs Δ M A (fun i e => h i (List.mem_append_left _ e)))
      (signs Δ M B (fun i e => h i (List.mem_append_right _ e)))
  | .arr A B, h => implies (signs Δ M A (fun i e => h i (List.mem_append_left _ e)))
      (signs Δ M B (fun i e => h i (List.mem_append_right _ e)))

def check (Δ : Cx) (M : Assignment) :
    (Γ : Cx) → Ren Γ Δ → Basis Δ M (Γ.flatMap names) →
    Sum (Tm Δ .zero) (Valuation (ctx M Γ))
  | [], _, _ => .inr .nil
  | A :: Γ, ρ, h =>
    match signs Δ M A (fun i e => h i (List.mem_append_left (Γ.flatMap names) e)) with
    | .inr (n,_) => .inl (app n (var (ρ .vz)))
    | .inl (_,v) =>
      match check Δ M Γ (fun _ x => ρ (.vs x))
        (fun i e => h i (List.mem_append_right (names A) e)) with
      | .inl z => .inl z
      | .inr d => .inr (Env.push d v)

def update (M : Assignment) (i : Nat) (A : Ty) : Assignment := fun j => if j = i then A else M j

def push {M : Assignment} {i : Nat} {xs : List Nat} (h : Basis Δ M xs)
    (s : Signed (B :: Δ) (.atom i) (D A)) : Basis (B :: Δ) (update M i A) (i :: xs) := by
  intro j e
  by_cases p : j = i
  · subst j; simpa only [update, if_true] using s
  · simp only [update, if_neg p]
    match h j ((List.mem_cons.mp e).resolve_left p) with
    | .inl (t,v) => exact .inl (t.wk, v)
    | .inr (n,m) => exact .inr (n.wk, m)

def Allowed (K M : Assignment) := ∀ i, M i = K i ∨ M i = .zero

theorem extend {K M : Assignment} (h : Allowed K M) (i : Nat) (p : A = K i ∨ A = .zero) :
    Allowed K (update M i A) := by
  intro j
  unfold update
  split
  · subst j; exact p
  · exact h j

/-- K gives as many codes as desired per true atom, with at least one
    spare code available even for an atom with no bound variable. -/
def branch (K : Assignment) (seed : ∀ i, D (K i)) (Γ : Cx) (T : Type) :
    (xs : List Nat) →
    (∀ Δ, Ren Γ Δ → (M : Assignment) → Allowed K M → Basis Δ M xs → Sum (Tm Δ .zero) T) →
    Sum (Tm Γ .zero) T
  | [], k => k Γ (fun _ x => x) K (fun _ => .inl rfl) (fun _ h => nomatch h)
  | i :: xs, k =>
    branch K seed Γ T xs fun Δ ρ M m h =>
      match k (.atom i :: Δ) (fun _ x => .vs (ρ x)) (update M i (K i)) (extend m i (.inl rfl))
        (push h (.inl (var .vz, seed i))) with
      | .inr t => .inr t
      | .inl failPos =>
        match k (neg (.atom i) :: Δ) (fun _ x => .vs (ρ x)) (update M i .zero) (extend m i (.inr rfl))
          (push h (.inr (var .vz, fun v => v))) with
        | .inr t => .inr t
        | .inl failNeg => .inl (app (lam failNeg) (lam failPos))

structure Model (Γ : Cx) (K : Assignment) where
  M : Assignment
  allowed : Allowed K M
  ground : GroundMap M
  env : Valuation (ctx M Γ)

def find (Γ : Cx) (K : Assignment) (k : GroundMap K) (seed : ∀ i, D (K i)) :
    Sum (Tm Γ .zero) (Model Γ K) :=
  branch K seed Γ (Model Γ K) (Γ.flatMap names) fun Δ ρ M m h =>
    match check Δ M Γ ρ h with
    | .inl z => .inl z
    | .inr d => .inr ⟨M, m, by
        intro i
        rcases m i with e | e
        · rw [e]; exact k i
        · rw [e]; trivial, d⟩

def repair (K : Assignment) (k : GroundMap K) (seed : ∀ i, D (K i))
    (consistent : Tm Γ .zero → False) : Model Γ K :=
  match find Γ K k seed with
  | .inl z => False.elim (consistent z)
  | .inr r => r

theorem keeps_names {K : Assignment} (r : Model Γ K) (i : Nat) (x : Tm Γ (.atom i)) :
    r.M i = K i := by
  rcases r.allowed i with h | h
  · exact h
  · have v : D (r.M i) := (x.inst r.M).eval r.env
    rw [h] at v
    exact Empty.elim v

end P15.Support
