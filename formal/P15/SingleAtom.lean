import P15.BranchInstances

/-! Reduce fixed reflection to judgments with just z : Z in context
    and no other atom at the interface. -/
namespace P15.SyntaxRel
open Tm Support
variable {Γ Δ : Cx} {A B : Ty} {i : Nat} {w : Transfer.Marks}

abbrev Z := Ty.atom 0

def OneName (xs : List Nat) := ∀ i ∈ xs, i = 0

def PointReflection : Prop :=
  ∀ ⦃A⦄ ⦃s t : Tm [Z] A⦄, OneName (names A) → FiniteEq s t → BetaEta s t

theorem point_of_fixed (h : Transfer.FixedReflection) : PointReflection := by
  intro A s t p e
  have m : Transfer.Marked (fun _ => true) [Z] A := by
    intro i d
    have k : i = 0 := by
      simp only [List.flatMap_cons,List.flatMap_nil, List.append_nil,names,Z,
        List.singleton_append,List.mem_cons] at d
      exact d.elim id (p i)
    subst i
    exact ⟨var .vz⟩
  exact h _ m ((Transfer.fixed_iff m).mpr e)

theorem point_apply (h : PointReflection) (z : Tm Δ Z) {s t : Tm Γ A}
    (c : OneName (Γ.flatMap names)) (a : OneName (names A))
    (e : FiniteEq s t) (σ : Sub Γ Δ) : BetaEta (s.sub σ) (t.sub σ) := by
  induction Γ generalizing A with
  | nil =>
    have p := h a (finite_candidate.wk (B := Z) e)
    have k := betaEta_sub p (Sub.cons z σ)
    rw [wk_cons,wk_cons] at k
    exact k
  | cons B Γ ih =>
    let τ : Sub Γ Δ := fun _ x => σ (.vs x)
    have p := ih (s := lam s) (t := lam t) (fun i d => c i (List.mem_append_right _ d))
      (fun i d => (List.mem_append.mp d).elim
        (fun v => c i (List.mem_append_left _ v)) (a i))
      (finite_candidate.plug (.lam .here) e) τ
    have k := (theory true).applyBoth p (.refl (σ .vz))
    have l := Conv.appβ (e := true) (s.sub (τ.up B)) (σ .vz)
    have r := Conv.appβ (e := true) (t.sub (τ.up B)) (σ .vz)
    rw [fill_up,Sub.eta] at l r
    exact l.symm.trans (k.trans r)

theorem point_family (w : Transfer.Marks) (A : Ty) :
    OneName (names (A.inst (Transfer.family w Z))) := by
  induction A with
  | atom i =>
    simp only [Ty.inst,Transfer.family]
    split <;> simp [OneName,names]
  | one | zero => simp [Ty.inst,OneName,names]
  | prod _ _ x y | sum _ _ x y | arr _ _ x y =>
    intro i e
    exact (List.mem_append.mp e).elim (x i) (y i)

theorem point_context (w : Transfer.Marks) (Γ : Cx) :
    OneName ((ctx (Transfer.family w Z) Γ).flatMap names) := by
  induction Γ with
  | nil => intro i e; cases e
  | cons A Γ ih =>
    intro i e
    exact (List.mem_append.mp e).elim (point_family w A i) (ih i)

abbrev bundle := Transfer.pack Ty.atom

def extra : (xs : List Nat) → Tm Γ (bundle xs)
  | [] => star
  | _ :: xs => right (extra xs)

def includeIn (x : Tm Γ (.atom i)) : (xs : List Nat) → i ∈ xs →
    Embed Γ (.atom i) (bundle xs)
  | [], e => False.elim (by cases e)
  | j :: xs, e =>
    if d : i = j then by
      subst j
      exact Embed.head x (bundle xs)
    else
      (includeIn x xs ((List.mem_cons.mp e).resolve_left d)).tail x (.atom j)

theorem eta_twice (M N : Assignment) (s t : Tm Γ A)
    (p : BetaEta ((s.inst M).inst N) ((t.inst M).inst N)) :
    BetaEta (s.inst (thenMap M N)) (t.inst (thenMap M N)) := by
  have aux {Γ Δ : Cx} {A B : Ty} {x y : Tm Γ A} {u v : Tm Δ B}
      (c : Γ = Δ) (a : A = B) (i : HEq x u) (j : HEq y v) (e : BetaEta x y) :
      BetaEta u v := by
    subst Δ B
    rw [← eq_of_heq i,← eq_of_heq j]
    exact e
  exact aux (twice_ctx M N Γ) (A.twice M N) (s.twice M N) (t.twice M N) p

/-- All interface atoms marked positive can share a syntactic name,
    even though they may later denote different types. The unit
    summand supplies the spare point. -/
theorem unbundle {s t : Tm Γ A} (m : Transfer.Marked w Γ A)
    (p : BetaEta ((s.inst (Transfer.family w Z)).wk (B := Z))
      (t.inst (Transfer.family w Z)).wk) : BetaEta s t := by
  let xs := Γ.flatMap names ++ names A
  let N : Assignment := fun _ => bundle xs
  have e := eta_twice _ N s t (specialize N (extra xs) p)
  have k := reflect_at (s := s) (t := t) .ids (by
    intro i d
    have q := m i d
    unfold thenMap Transfer.family
    split
    · rename_i v
      rw [if_pos v] at q
      obtain ⟨x⟩ := q
      exact (includeIn x xs d).admits
    · rename_i v
      rw [if_neg v] at q
      obtain ⟨n⟩ := q
      exact empty_admits n) e
  rw [sub_ids,sub_ids] at k
  exact k

theorem fixed_of_point (h : PointReflection) : Transfer.FixedReflection := by
  intro Γ A s t w m e
  apply unbundle m
  have k := point_apply h (var .vz : Tm (Z :: ctx (Transfer.family w Z) Γ) Z)
    (point_context w Γ) (point_family w A)
    (finite_ambiguous (Transfer.family w Z) ((Transfer.fixed_iff m).mp e)) .shift
  rw [shift_eq,shift_eq] at k
  exact k

theorem fixed_iff_point : Transfer.FixedReflection ↔ PointReflection :=
  ⟨point_of_fixed,fixed_of_point⟩

theorem maximum_iff_one : Maximum BetaEta ↔ TwoInstances ∧ PointReflection := by
  rw [Transfer.maximum_iff_fixed,atomCase_iff,fixed_iff_point]

end P15.SyntaxRel
