import P15.Faces

/-! Under a name extension by X, the free coordinates are exactly
    the keys outside the image of the old ones. An embedding of
    the old world preserves and reflects this distinction. -/
namespace P15.Diagrams

def part {A : Type} (l : Listing A) (p : A → Prop) [DecidablePred p] :
    Listing {x // p x} := by
  letI := l.eq
  refine ⟨l.elems.filterMap (fun x => if h : p x then some ⟨x,h⟩ else none),?_,inferInstance⟩
  rintro ⟨x,h⟩
  exact List.mem_filterMap.mpr ⟨x,l.covers x,by simp [h]⟩

variable {I L R U S T : World}

def New (F : Family) (S : World) (X : Block) (x : F.Obj (S.add X)) : Prop :=
  ∀ y, F.up (old S X) y ≠ x

abbrev newDec (F : Family) (S : World) (X : Block) : DecidablePred (New F S X) :=
  letI := (F.list (S.add X)).eq
  fun x => (F.list S).allDec (fun y => F.up (old S X) y ≠ x)

theorem new_iff (F : Family) (f : Map S T) (X : Block) (x : F.Obj (S.add X)) :
    New F T X (F.up (f.add X) x) ↔ New F S X x := by
  constructor
  · intro u y e
    exact u (F.up f y) ((F.commute (old_square f X) y).symm.trans (congrArg _ e))
  · intro u y e
    obtain ⟨z,h,_⟩ := F.common (old_square f X) x y e.symm
    exact u z h

def Family.fresh (F : Family) (X : Block) : Family where
  Obj S := {x // New F S X x}
  list S := @part _ (F.list _) (New F S X) (newDec F S X)
  up f x := ⟨F.up (f.add X) x.val,(new_iff F f X x.val).mpr x.property⟩
  inj f := by
    intro x y h
    exact Subtype.ext (F.inj _ (congrArg Subtype.val h))
  id x := Subtype.ext ((F.add X).id x.val)
  seq f g x := Subtype.ext ((F.add X).seq f g x.val)
  common := by
    intro I L R U a b c d sq l r e
    obtain ⟨i,u,v⟩ := F.common (sq.add X) l.val r.val (congrArg Subtype.val e)
    have h := (new_iff F a X i).mp (u.symm ▸ l.property)
    exact ⟨⟨i,h⟩,Subtype.ext u,Subtype.ext v⟩

abbrev Bits (F : Family) (S : World) := F.Obj S → Bool

def push {A B : Type} (l : Listing A) (t : Listing B) (f : A → B)
    (v : A → Bool) (b : B) : Bool :=
  l.elems.any (fun a => @decide _ (t.eq (f a) b) && v a)

theorem push_iff {A B : Type} (l : Listing A) (t : Listing B) (f : A → B)
    (v : A → Bool) (b : B) : push l t f v b = true ↔ ∃ a, f a = b ∧ v a = true := by
  letI := t.eq
  simp [push,l.covers]

theorem extend_bits {A B : Type} (l : Listing A) (u : Listing B) (a : A → B)
    (inj : Function.Injective a) (v : A → Bool) :
    ∃ w : B → Bool, w ∘ a = v := by
  refine ⟨push l u a v,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,push_iff]
  constructor
  · rintro ⟨y,h,e⟩
    exact inj h ▸ e
  · exact fun h => ⟨x,rfl,h⟩

theorem join_bits {I L R U : Type} (ls : Listing L) (rs : Listing R) (us : Listing U)
    {a : I → L} {b : I → R} {c : L → U} {d : R → U}
    (left : Function.Injective c) (right : Function.Injective d) (sq : Shared a b c d)
    (v : L → Bool) (w : R → Bool) (h : v ∘ a = w ∘ b) :
    ∃ u : U → Bool, u ∘ c = v ∧ u ∘ d = w := by
  let l := push ls us c v
  let r := push rs us d w
  refine ⟨fun x => l x || r x,?_,?_⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Bool.or_eq_true,l,r,push_iff]
    constructor
    · rintro (⟨y,e,p⟩|⟨y,e,p⟩)
      · exact left e ▸ p
      · obtain ⟨i,rfl,rfl⟩ := sq x y e.symm
        exact (congrFun h i).trans p
    · exact fun p => .inl ⟨x,rfl,p⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Bool.or_eq_true,l,r,push_iff]
    constructor
    · rintro (⟨y,e,p⟩|⟨y,e,p⟩)
      · obtain ⟨i,rfl,rfl⟩ := sq y x e
        exact (congrFun h i).symm.trans p
      · exact right e ▸ p
    · exact fun p => .inr ⟨x,rfl,p⟩

end P15.Diagrams
