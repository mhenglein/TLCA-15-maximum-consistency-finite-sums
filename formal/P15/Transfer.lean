import P15.Split

/-! Transport a finite disagreement to any larger atom sizes with
    the same support. Only the context and result need retractions. -/
namespace P15.Transfer
open Tm Support

abbrev Relations (M N : Assignment) := ∀ i, D (M i) → D (N i) → Prop
abbrev V (M : Assignment) (A : Ty) := D (A.inst M)

variable {M N : Assignment} {Γ Δ : Cx} {A B : Ty}

def link (r : Relations M N) : (A : Ty) → V M A → V N A → Prop
  | .atom i, x, y => r i x y
  | .zero, _, _ => False
  | .one, _, _ => True
  | .prod A B, x, y => link r A x.1 y.1 ∧ link r B x.2 y.2
  | .sum A B, x, y =>
    match x, y with
    | .inl u, .inl v => link r A u v
    | .inr u, .inr v => link r B u v
    | _, _ => False
  | .arr A B, f, g => ∀ x y, link r A x y → link r B (f x) (g y)

variable {r : Relations M N}

def Together (r : Relations M N) (Γ : Cx) (g : Valuation (ctx M Γ)) (d : Valuation (ctx N Γ)) :=
  ∀ ⦃A⦄ (x : Var Γ A), link r A (g (x.inst M)) (d (x.inst N))

theorem Together.push {g : Valuation (ctx M Γ)} {d : Valuation (ctx N Γ)}
    (q : Together r Γ g d) {x : V M A} {y : V N A} (a : link r A x y) :
    Together r (A :: Γ) (g.push x) (d.push y) := by
  intro B v
  cases v with
  | vz => exact a
  | vs z => exact q z

theorem fundamental (t : Tm Γ A) {g : Valuation (ctx M Γ)} {d : Valuation (ctx N Γ)}
    (q : Together r Γ g d) : link r A ((t.inst M).eval g) ((t.inst N).eval d) := by
  induction t with
  | var x => exact q x
  | star => trivial
  | abort z _ => exact Empty.elim ((z.inst M).eval g)
  | pair _ _ p k => exact ⟨p q,k q⟩
  | fst _ p => exact (p q).1
  | snd _ p => exact (p q).2
  | left _ p | right _ p => exact p q
  | app _ _ i j => exact i q _ _ (j q)
  | lam _ h => exact fun _ _ p => h (q.push p)
  | split t l u i j k =>
    have h := i q
    simp only [inst,eval]
    cases a : (t.inst M).eval g <;> cases b : (t.inst N).eval d <;> erw [a,b] at h ⊢
    · exact j (q.push h)
    · exact False.elim h
    · exact False.elim h
    · exact k (q.push h)

structure Lift {α β : Type} (R : α → β → Prop) where
  up : α → β
  down : β → α
  related : ∀ x, R x (up x)
  recover : ∀ x y, R x y → down y = x

def liftType (r : Relations M N) : (A : Ty) → (∀ i ∈ names A, Lift (r i)) → Lift (link r A)
  | .atom i, h => by
    let l := h i List.mem_cons_self
    exact ⟨l.up,l.down,l.related,l.recover⟩
  | .one, _ => ⟨fun _ => (),fun _ => (),fun _ => trivial,fun _ _ _ => rfl⟩
  | .zero, _ => ⟨Empty.elim, Empty.elim, fun x => Empty.elim x, fun x => Empty.elim x⟩
  | .prod A B, h =>
    let a := liftType r A (fun i e => h i (List.mem_append_left _ e))
    let b := liftType r B (fun i e => h i (List.mem_append_right _ e))
    ⟨fun x => (a.up x.1,b.up x.2),fun y => (a.down y.1,b.down y.2),
      fun x => ⟨a.related _,b.related _⟩,
      fun x y e => Prod.ext (a.recover _ _ e.1) (b.recover _ _ e.2)⟩
  | .sum A B, h =>
    let a := liftType r A (fun i e => h i (List.mem_append_left _ e))
    let b := liftType r B (fun i e => h i (List.mem_append_right _ e))
    ⟨Sum.map a.up b.up,Sum.map a.down b.down,
      by
        intro x
        cases x with
        | inl u => exact a.related u
        | inr u => exact b.related u,
      by
        intro x y e
        cases x <;> cases y
        · exact congrArg Sum.inl (a.recover _ _ e)
        · exact False.elim e
        · exact False.elim e
        · exact congrArg Sum.inr (b.recover _ _ e)⟩
  | .arr A B, h =>
    let a := liftType r A (fun i e => h i (List.mem_append_left _ e))
    let b := liftType r B (fun i e => h i (List.mem_append_right _ e))
    ⟨fun f y => b.up (f (a.down y)),fun g x => b.down (g (a.up x)),
      by
        intro f x y e
        dsimp only
        rw [a.recover x y e]
        exact b.related _,
      by
        intro f g k
        funext x
        exact b.recover _ _ (k x (a.up x) (a.related x))⟩

theorem promote (r : Relations M N) (Γ : Cx) (h : ∀ i ∈ Γ.flatMap names, Lift (r i))
    (g : Valuation (ctx M Γ)) : ∃ d, Together r Γ g d := by
  induction Γ with
  | nil => exact ⟨.nil,fun _ x => nomatch x⟩
  | cons A Γ ih =>
    obtain ⟨d,q⟩ := ih (fun i e => h i (List.mem_append_right _ e)) (fun _ x => g (.vs x))
    let a := liftType r A (fun i e => h i (List.mem_append_left _ e))
    have k := q.push (a.related (g .vz))
    have same : Env.push (fun _ x => g (.vs x)) (g .vz) = g := by
      funext _ v; cases v <;> rfl
    rw [same] at k
    exact ⟨_,k⟩

theorem transfer (r : Relations M N) (s t : Tm Γ A)
    (h : ∀ i ∈ Γ.flatMap names ++ names A, Lift (r i))
    (p : Agree emptyAtoms (s.inst N) (t.inst N)) : Agree emptyAtoms (s.inst M) (t.inst M) := by
  intro g
  obtain ⟨d,q⟩ := promote r Γ (fun i e => h i (List.mem_append_left _ e)) g
  let a := liftType r A (fun i e => h i (List.mem_append_right _ e))
  exact (a.recover _ _ (fundamental s q)).symm.trans
    ((congrArg a.down (p d)).trans (a.recover _ _ (fundamental t q)))

end P15.Transfer
