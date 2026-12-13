import P15.FreeBits

/-! A table is a function on the new Boolean coordinates.
    The frame of Descent has constant output over this cube.
    The same construction handles name and rank embeddings. -/
namespace P15.Diagrams
open Descent

def cube (C O : Type) : Frame := ⟨C → Bool,fun _ => O⟩

def cubeMap {A B X Y : Type} (l : Listing A) (u : Listing B)
    {f : A → B} {g : X → Y} (a : Function.Injective f) (b : Function.Injective g) :
    Edge (cube A X) (cube B Y) where
  cut v := v ∘ f
  onto := extend_bits l u f a
  up _ := g
  inj _ _ _ h := b h

def lift {A B X Y : Type} (f : A → B) (g : X → Y)
    (t : (A → Bool) → X) (v : B → Bool) := g (t (v ∘ f))

theorem lift_inj {A B X Y : Type} (l : Listing A) (u : Listing B)
    {f : A → B} {g : X → Y} (a : Function.Injective f) (b : Function.Injective g) :
    Function.Injective (lift f g) :=
  fun _ _ h => (cubeMap l u a b).injective _ _ h

theorem lift_shared {I L R U A B C D : Type}
    (i : Listing I) (l : Listing L) (r : Listing R) (u : Listing U)
    {a : I → L} {b : I → R} {c : L → U} {d : R → U}
    {x : A → B} {y : A → C} {z : B → D} {w : C → D}
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ic : Function.Injective c) (id : Function.Injective d)
    (ix : Function.Injective x) (iy : Function.Injective y)
    (iz : Function.Injective z) (iw : Function.Injective w)
    (p : Shared a b c d) (q : Shared x y z w) :
    Shared (lift a x) (lift b y) (lift c z) (lift d w) := by
  have j : Join (cubeMap i l ia ix) (cubeMap i r ib iy)
      (cubeMap l u ic iz) (cubeMap r u id iw) := join_bits l r u ic id p
  have meet : Intersect (cubeMap i l ia ix) (cubeMap i r ib iy)
      (cubeMap l u ic iz) (cubeMap r u id iw) := by
    intro _ _ h k s t e
    obtain ⟨v,hx,hy⟩ := q s t e
    refine ⟨v,?_,?_⟩
    · cases h; exact hx
    · cases k; exact hy
  exact fun _ _ e => Descent.tables (i.arr Coordinates.bool) j meet e

variable {S T : World}

def Family.tables (F G : Family) : Family where
  Obj S := Bits F S → G.Obj S
  list S := ((F.list S).arr Coordinates.bool).arr (G.list S)
  up f := lift (F.up f) (G.up f)
  inj f := lift_inj (F.list _) (F.list _) (F.inj f) (G.inj f)
  id := by
    intro S x
    funext v
    have e : v ∘ F.up (Map.id S) = v := funext (fun y => congrArg v (F.id y))
    rw [lift,G.id,e]
  seq := by
    intro S T U f g x
    funext v
    have e : v ∘ F.up (f.seq g) = (v ∘ F.up g) ∘ F.up f :=
      funext (fun y => congrArg v (F.seq f g y))
    simp only [lift,G.seq,e]
  common := by
    intro I L R U a b c d s
    exact lift_shared (F.list I) (F.list L) (F.list R) (F.list U)
      (F.inj a) (F.inj b) (F.inj c) (F.inj d)
      (G.inj a) (G.inj b) (G.inj c) (G.inj d) (F.common s) (G.common s)

def attach (F : Family) (S : World) (X : Block)
    (v : Bits F S) (w : Bits (F.fresh X) S) : Bits F (S.add X) :=
  letI := newDec F S X
  fun x => if h : New F S X x then w ⟨x,h⟩
    else push (F.list S) (F.list _) (F.up (old S X)) v x

theorem attach_old (F : Family) (S : World) (X : Block)
    (v : Bits F S) (w : Bits (F.fresh X) S) (y : F.Obj S) :
    attach F S X v w (F.up (old S X) y) = v y := by
  have h : ¬New F S X (F.up (old S X) y) := fun u => u y rfl
  rw [attach,dif_neg h]
  apply Bool.eq_iff_iff.mpr
  rw [push_iff]
  constructor
  · rintro ⟨x,k,p⟩
    exact F.inj _ k ▸ p
  · exact fun p => ⟨y,rfl,p⟩

theorem attach_new (F : Family) (S : World) (X : Block)
    (v : Bits F S) (w : Bits (F.fresh X) S) (y : (F.fresh X).Obj S) :
    attach F S X v w y.val = w y := by
  rw [attach,dif_pos y.property]
  rfl

theorem search {A B : Type} (a : Listing A) (b : Listing B) (f : A → B) (x : B) :
    (∃ y, f y = x) ∨ ∀ y, f y ≠ x := by
  letI := b.eq
  have test (ys : List A) : (∃ y, f y = x) ∨ ∀ y ∈ ys, f y ≠ x := by
    induction ys with
    | nil => exact .inr (by intro _ h; cases h)
    | cons y ys ih =>
      by_cases h : f y = x
      · exact .inl ⟨y,h⟩
      · exact ih.imp_right (fun a => List.forall_mem_cons.mpr ⟨h,a⟩)
  exact (test a.elems).imp_right (fun h y => h y (a.covers y))

theorem present_or_new (F : Family) (S : World) (X : Block) (x : F.Obj (S.add X)) :
    (∃ y, F.up (old S X) y = x) ∨ New F S X x :=
  search (F.list S) (F.list _) (F.up (old S X)) x

def free (F : Family) (S : World) (X : Block) (u : Bits F (S.add X)) :
    Bits (F.fresh X) S := fun y => u y.val

theorem recover (F : Family) (S : World) (X : Block) (u : Bits F (S.add X)) :
    attach F S X (u ∘ F.up (old S X)) (free F S X u) = u := by
  funext x
  rcases present_or_new F S X x with ⟨y,rfl⟩|h
  · exact attach_old F S X _ _ y
  · exact attach_new F S X _ _ ⟨x,h⟩

theorem attach_natural (F : Family) (f : Map S T) (X : Block)
    (v : Bits F T) (w : Bits (F.fresh X) T) :
    attach F T X v w ∘ F.up (f.add X) =
      attach F S X (v ∘ F.up f) (w ∘ (F.fresh X).up f) := by
  funext x
  rw [Function.comp_apply]
  rcases present_or_new F S X x with ⟨y,rfl⟩|h
  · rw [F.commute (old_square f X) y,attach_old,attach_old]
    rfl
  · let z : (F.fresh X).Obj S := ⟨x,h⟩
    exact (attach_new F T X v w ((F.fresh X).up f z)).trans
      (attach_new F S X (v ∘ F.up f) (w ∘ (F.fresh X).up f) z).symm

end P15.Diagrams
