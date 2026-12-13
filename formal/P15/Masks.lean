import P15.Points

namespace P15
open Tm Support

def bits : Assignment := fun _ => two
theorem bits_ground : GroundMap bits := fun _ => ⟨trivial,trivial⟩

/-- Finite search. Only atoms in U may be empty. -/
def masks : List Nat → List Assignment
  | [] => [bits]
  | i :: U => (masks U).flatMap fun M => [update M i two, update M i .zero]

variable {Γ Δ : Cx} {A B : Ty} {M N : Assignment} {U : List Nat}

theorem maskProperties (h : M ∈ masks U) : Allowed bits M ∧ ∀ i, i ∉ U → M i = two := by
  induction U generalizing M with
  | nil =>
    have e := List.mem_singleton.mp h
    subst M
    exact ⟨fun _ => .inl rfl, fun _ _ => rfl⟩
  | cons i U ih =>
    obtain ⟨N,n,k⟩ := List.mem_flatMap.mp h
    obtain ⟨legal,rest⟩ := ih n
    have away (T : Ty) (j : Nat) (l : j ∉ i :: U) : update N i T j = two := by
      simp only [List.mem_cons, not_or] at l
      rw [update, if_neg l.1, rest j l.2]
    rcases List.mem_cons.mp k with e | e
    · subst M
      exact ⟨extend legal i (.inl rfl), away _⟩
    · have a := List.mem_singleton.mp e
      subst M
      exact ⟨extend legal i (.inr rfl), away _⟩

theorem maskGround (h : M ∈ masks U) : GroundMap M := by
  intro i
  rcases (maskProperties h).1 i with e | e
  · rw [e]; exact bits_ground i
  · rw [e]; trivial

theorem maskMatch (h : Allowed bits M) (U : List Nat) :
    ∃ N ∈ masks U, ∀ i ∈ U, M i = N i := by
  induction U with
  | nil => exact ⟨bits, List.mem_singleton.mpr rfl, by intro _ a; cases a⟩
  | cons i U ih =>
    obtain ⟨N,n,k⟩ := ih
    refine ⟨update N i (M i), List.mem_flatMap.mpr ⟨N,n,?_⟩, ?_⟩
    · rcases h i with e | e <;> rw [e] <;> simp [bits]
    · intro j l
      by_cases p : j = i
      · rw [p, update, if_pos rfl]
      · rw [update, if_neg p, k j ((List.mem_cons.mp l).resolve_left p)]

theorem sameInst (h : ∀ i ∈ names A, M i = N i) : A.inst M = A.inst N := by
  induction A with
  | atom i => exact h _ List.mem_cons_self
  | zero | one => rfl
  | prod X Y a b | sum X Y a b | arr X Y a b =>
    simp only [Ty.inst]
    rw [a (fun i k => h i (List.mem_append_left _ k)), b (fun i k => h i (List.mem_append_right _ k))]

theorem envChange (g : Valuation (ctx M Γ)) (e : ∀ ⦃A⦄, Var Γ A → A.inst M = A.inst N) :
    Nonempty (Valuation (ctx N Γ)) := by
  induction Γ with
  | nil => exact ⟨.nil⟩
  | cons X Γ ih =>
    obtain ⟨k⟩ := ih (fun _ x => g (.vs x)) (fun _ x => e (.vs x))
    exact ⟨k.push (cast (congrArg D (e .vz)) (g .vz))⟩

theorem BasisCtx.satisfy (a : BasisCtx U Γ) (z : Tm Γ .zero → False) :
    ∃ N ∈ masks U, Nonempty (Valuation (ctx N Γ)) := by
  let r := repair bits bits_ground (fun _ => run yes) z
  obtain ⟨N,n,k⟩ := maskMatch r.allowed U
  refine ⟨N,n,envChange r.env ?_⟩
  intro A x
  rcases a x with ⟨i,rfl⟩ | ⟨_,b⟩
  · by_cases iU : i ∈ U
    · exact k i iU
    · exact (keeps_names r i (var x)).trans ((maskProperties n).2 i iU).symm
  · exact sameInst (fun i h => k i (b i h))

def Var.pos {Γ A} : Var Γ A → Nat
  | .vz => 0
  | .vs x => x.pos + 1

theorem Var.same_pos (x y : Var Γ A) (h : x.pos = y.pos) : x = y := by
  induction x with
  | vz => cases y with
    | vz => rfl
    | vs => exact False.elim (Nat.succ_ne_zero _ h.symm)
  | vs x ih => cases y with
    | vz => exact False.elim (Nat.succ_ne_zero _ h)
    | vs y => exact congrArg Var.vs (ih y (Nat.succ.inj h))

theorem Var.inst_pos (x : Var Γ A) : (x.inst M).pos = x.pos := by
  induction x <;> simp [Var.inst, pos, *]

theorem bitVariables (g : Valuation Γ) {x y : Var Γ two}
    (p : ∀ d : Valuation Γ, d x = d y) : x.pos = y.pos := by
  let v : Nat → D two := fun j => if x.pos = j then run yes else run no
  let d : Valuation Γ := fun B z =>
    if h : B = two then cast (congrArg D h.symm) (v z.pos) else g z
  have k : v x.pos = v y.pos := by simpa only [d, dif_pos rfl, cast_eq] using p d
  by_cases e : x.pos = y.pos
  · exact e
  · simp only [v, if_pos rfl, if_neg e] at k
    cases k

def AtMasks (U : List Nat) : Rel := fun {_ _} s t =>
  ∀ M ∈ masks U, Agree emptyAtoms (s.inst M) (t.inst M)

theorem BasisCtx.distinguish (a : BasisCtx U Γ) (z : Tm Γ .zero → False)
    {i : Nat} {x y : Var Γ (.atom i)} (p : AtMasks U (var x) (var y)) : x = y := by
  obtain ⟨N,n,⟨g⟩⟩ := a.satisfy z
  apply x.same_pos
  have q : ∀ d : Valuation (ctx N Γ), d (x.inst N) = d (y.inst N) := p N n
  have v : D (N i) := g (x.inst N)
  have b : N i = two := by
    rcases (maskProperties n).1 i with h | h
    · exact h
    · rw [h] at v; exact Empty.elim v
  have lift (T : Ty) (e : T = two) (u w : Var (ctx N Γ) T)
      (k : ∀ d : Valuation (ctx N Γ), d u = d w) : u.pos = w.pos := by
    subst T
    exact bitVariables g k
  exact (x.inst_pos (M := N)).symm.trans
    ((lift (N i) b (x.inst N) (y.inst N) q).trans (y.inst_pos (M := N)))

end P15
