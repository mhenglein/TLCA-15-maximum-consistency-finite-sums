import P15.SemanticInputs

/-! Interpret the named variables by induction on type height. The
    function at a name need only decode probes at smaller types. -/
namespace P15.Diagrams
open Transfer SyntaxRel
open Samples (height)
variable {U T : World} {A B : Ty} {n s k : Nat} {M : Assignment}
variable {d : Diagram (n+1) U} {c : Code (n+1) U M} {e e' : Values U M}

theorem AgreeBelow.swap (w : AgreeBelow k e e') : AgreeBelow k e' e :=
  fun _ x h => (w x h).symm

theorem Takes.change (a : Simple A) (b : height A ≤ k) (w : AgreeBelow k e e')
    {r : HeadFn n U A} {v : V M A} (h : Takes s d c e A r v) : Takes s d c e' A r v := by
  induction a with
  | point | tag => exact h
  | arr a _ _ ih =>
    intro x t g
    rw [height] at b
    exact ih (by omega) (h x t (g.change a (by omega) w.swap))

def ofNames (f : ∀ x, V M (U.ty x)) : Values U M :=
  fun _ x => x.property ▸ f x.val

theorem ofNames_at (f : ∀ x, V M (U.ty x)) (x : U.Name) :
    ofNames f (⟨x,rfl⟩ : Typed U (U.ty x)) = f x := rfl

def ServesAt (s : Nat) (d : Diagram (n+1) U) (c : Code (n+1) U M)
    (e : Values U M) (A : Ty) (x : Typed U A) :=
  Takes s d c e A (pack (n+1) x) (e x)

theorem model_below (m : GroundMap M) (v₀ : V M Z) (ci : Function.Injective c)
    (u : Universal (keys (n+1) two) T k d) (a : AllSimple U)
    (w : ∀ x, CanTest T s k (U.ty x)) (i : Nat) :
    ∃ e : Values U M, ∀ {A} (x : Typed U A), height A < i → ServesAt s d c e A x := by
  induction i with
  | zero =>
    obtain ⟨f,_⟩ := Descent.gather (Y := fun x => V M (U.ty x)) U.names
      (fun _ _ => True) (by intro x; obtain ⟨v⟩ := fallback v₀ (a x); exact ⟨v,trivial⟩)
    exact ⟨ofNames f,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ i ih =>
    obtain ⟨e,h⟩ := ih
    let R := fun x (v : V M (U.ty x)) =>
      Takes s d c e (U.ty x) (pack (n+1) (⟨x,rfl⟩ : Typed U (U.ty x))) v ∧
        (height (U.ty x) < i → v = e ⟨x,rfl⟩)
    have step (x : U.Name) : ∃ v, R x v := by
      by_cases b : height (U.ty x) < i
      · exact ⟨_,h ⟨x,rfl⟩ b,fun _ => rfl⟩
      obtain ⟨v,r⟩ := buildHead m v₀ ci u (a x) (w x) (pack (n+1) ⟨x,rfl⟩) e
      exact ⟨v,r,fun t => False.elim (b t)⟩
    obtain ⟨f,r⟩ := Descent.gather U.names R step
    have eq : AgreeBelow i e (ofNames f) := by
      rintro A ⟨x,hx⟩ b
      subst A
      exact ((r x).2 b).symm
    refine ⟨ofNames f,?_⟩
    rintro A ⟨x,hx⟩ b
    subst A
    exact Takes.change (a x) (Nat.le_of_lt_succ b) eq (r x).1

theorem model (m : GroundMap M) (v₀ : V M Z) (ci : Function.Injective c)
    (u : Universal (keys (n+1) two) T k d) (a : AllSimple U)
    (w : ∀ x, CanTest T s k (U.ty x)) :
    ∃ e : Values U M, ∀ {A} (x : Typed U A), ServesAt s d c e A x := by
  obtain ⟨e,h⟩ := model_below m v₀ ci u a w (Samples.bound (U.names.elems.map U.ty))
  refine ⟨e,?_⟩
  rintro A ⟨x,hx⟩
  subst A
  apply h
  have g : U.ty x ∈ U.names.elems.map U.ty := List.mem_map.mpr ⟨x,U.names.covers x,rfl⟩
  generalize U.names.elems.map U.ty = Γ at g ⊢
  induction Γ with
  | nil => cases g
  | cons A Γ ih =>
    rw [Samples.bound]
    rcases List.mem_cons.mp g with r|r
    · rw [r]; omega
    · have y := ih r
      omega

end P15.Diagrams
