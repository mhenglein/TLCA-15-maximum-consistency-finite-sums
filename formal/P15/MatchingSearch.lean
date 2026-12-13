import P15.Matching

/-! All candidate matches can be checked by finite search.
    The contexts and embeddings tested depend only on a size bound
    and the finite world. No equality test on syntax is needed. -/
namespace P15.Diagrams
open Transfer SyntaxRel
variable {S U : World} {A B : Ty} {n : Nat} {M : Assignment}

def exists_dec {X : Type} (l : Listing X) (p : X → Prop) (d : DecidablePred p) :
    Decidable (∃ x, p x) := by
  if h : ∃ x ∈ l.elems, p x then
    exact isTrue (by obtain ⟨x,_,q⟩ := h; exact ⟨x,q⟩)
  else exact isFalse (fun ⟨x,q⟩ => h ⟨x,l.covers _,q⟩)

def Map.good (S U : World) (f : S.Name → U.Name) :=
  Function.Injective f ∧ ∀ x, U.ty (f x) = S.ty x

def maps (S U : World) : Listing (Map S U) := by
  let l := S.names.arr U.names
  letI := l.eq
  letI := S.names.eq
  letI := U.names.eq
  letI : DecidablePred (Map.good S U) := by
    intro f
    letI : Decidable (Function.Injective f) :=
      @Listing.allDec _ S.names (fun x => ∀ y, f x = f y → x = y)
        (fun x => S.names.allDec (fun y => f x = f y → x = y))
    letI := S.names.allDec (fun x => U.ty (f x) = S.ty x)
    unfold Map.good
    exact inferInstance
  let m := part l (Map.good S U)
  let mk := fun f : {f // Map.good S U f} => Map.mk (S := S) (T := U) f.val f.property.1 f.property.2
  refine ⟨m.elems.map mk,?_,?_⟩
  · intro f
    exact List.mem_map.mpr ⟨⟨f.act,f.inj,f.typed⟩,m.covers _,rfl⟩
  · intro f g
    if h : f.act = g.act then exact isTrue (Map.ext _ _ (congrFun h))
    else exact isFalse (fun e => h (congrArg Map.act e))

def checkMatch (m : GroundMap M) (d : Diagram n U) (c : Code n U M) (e : Values U M)
    (A : Ty) (s : Simple A) {S : World} (f : Map S U) (t : (table (keys n) A).Obj S)
    (v : V M A) : Decidable (Matches d c e A f t v) := by
  match A with
  | .arr A B =>
    have sb : Simple B := by cases s; assumption
    letI := (maps S U).eq
    rw [Matches]
    refine @Listing.allDec _ (maps _ _) _ ?_
    intro g
    letI := checkMatch m d c e B sb g (t (extra d g)) (v (e (lastName g)))
    exact inferInstance
  | .atom i =>
    obtain rfl : i = 0 := by cases s; rfl
    letI := (present _ (m.ty Z)).values.eq
    rw [Matches]
    exact inferInstanceAs (Decidable ((v : D (Z.inst M)) = _))
  | .sum A B =>
    obtain ⟨rfl,rfl⟩ : A = .one ∧ B = .one := by cases s; exact ⟨rfl,rfl⟩
    rw [Matches]
    exact (present _ (m.ty two)).values.eq _ _
  | .one | .zero | .prod _ _ => exact False.elim (by cases s)

def contexts (U : World) : Nat → List Cx
  | 0 => [[]]
  | k+1 => [] :: U.names.elems.flatMap (fun x => (contexts U k).map (List.cons (U.ty x)))

theorem context_length {Γ} (h : Γ ∈ contexts U n) : Γ.length ≤ n := by
  induction n generalizing Γ with
  | zero => obtain rfl := List.mem_singleton.mp h; exact Nat.le_refl _
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|p
    · exact Nat.zero_le _
    obtain ⟨_,_,r⟩ := List.mem_flatMap.mp p
    obtain ⟨_,w,rfl⟩ := List.mem_map.mp r
    exact Nat.succ_le_succ (ih w)

theorem context_mem {Γ} (f : Map (namesOf Γ) U) (h : Γ.length ≤ n) : Γ ∈ contexts U n := by
  induction n generalizing Γ with
  | zero =>
    have a := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst Γ
    exact List.mem_cons_self
  | succ n ih =>
    cases Γ with
    | nil => exact List.mem_cons_self
    | cons A Γ =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨f.act (.inr ()),U.names.covers _,?_⟩
      have b := ih ((old (namesOf Γ) (oneName A)).seq f) (Nat.le_of_succ_le_succ h)
      exact List.mem_map.mpr ⟨Γ,b,congrArg (fun X => X :: Γ) (f.typed (.inr ()))⟩

end P15.Diagrams
