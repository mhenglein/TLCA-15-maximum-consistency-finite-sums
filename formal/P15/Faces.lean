import P15.Syntax
import P15.Coordinates

/-! Finite typed worlds. A square is the intersection of two
    embeddings of worlds. Rank changes are separate embeddings
    of families, so the earlier keys can be tracked explicitly. -/
namespace P15.Diagrams

structure World where
  Name : Type
  names : Listing Name
  ty : Name → Ty

structure Map (S T : World) where
  act : S.Name → T.Name
  inj : Function.Injective act
  typed : ∀ x, T.ty (act x) = S.ty x

variable {I L R U S T : World}

def Map.id (S : World) : Map S S :=
  ⟨fun x => x,fun _ _ h => h,fun _ => rfl⟩

def Map.seq (f : Map S T) (g : Map T U) : Map S U :=
  ⟨fun x => g.act (f.act x),fun _ _ h => f.inj (g.inj h),
    fun x => (g.typed _).trans (f.typed x)⟩

theorem Map.ext (f g : Map S T) (h : ∀ x, f.act x = g.act x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

def Shared {A B C D : Type} (a : A → B) (b : A → C) (c : B → D) (d : C → D) :=
  ∀ l r, c l = d r → ∃ i, a i = l ∧ b i = r

structure Square (a : Map I L) (b : Map I R) (c : Map L U) (d : Map R U) : Prop where
  commute : a.seq c = b.seq d
  common : Shared a.act b.act c.act d.act

/-- A family of finite sets with embeddings that preserve intersections. -/
structure Family where
  Obj : World → Type
  list : ∀ S, Listing (Obj S)
  up : ∀ {S T}, Map S T → Obj S → Obj T
  inj : ∀ {S T} (f : Map S T), Function.Injective (up f)
  id : ∀ {S} (x : Obj S), up (Map.id S) x = x
  seq : ∀ {S T U} (f : Map S T) (g : Map T U) x, up (f.seq g) x = up g (up f x)
  common : ∀ {I L R U} {a : Map I L} {b : Map I R} {c : Map L U} {d : Map R U},
    Square a b c d → Shared (up a) (up b) (up c) (up d)

variable {a : Map I L} {b : Map I R} {c : Map L U} {d : Map R U}

theorem Family.commute (F : Family) (sq : Square a b c d) (x : F.Obj I) :
    F.up c (F.up a x) = F.up d (F.up b x) := by
  rw [← F.seq,← F.seq,sq.commute]

def Family.const {A : Type} (l : Listing A) : Family where
  Obj _ := A
  list _ := l
  up _ := fun x => x
  inj _ := fun _ _ h => h
  id _ := rfl
  seq _ _ _ := rfl
  common _ := fun x _ e => ⟨x,rfl,e⟩

def Family.pair (F G : Family) : Family where
  Obj S := F.Obj S × G.Obj S
  list S := (F.list S).prod (G.list S)
  up f x := (F.up f x.1,G.up f x.2)
  inj f := by
    intro x y h
    exact Prod.ext (F.inj f (congrArg Prod.fst h)) (G.inj f (congrArg Prod.snd h))
  id x := Prod.ext (F.id x.1) (G.id x.2)
  seq f g x := Prod.ext (F.seq f g x.1) (G.seq f g x.2)
  common sq := by
    intro l r e
    obtain ⟨x,u,v⟩ := F.common sq l.1 r.1 (congrArg Prod.fst e)
    obtain ⟨y,w,z⟩ := G.common sq l.2 r.2 (congrArg Prod.snd e)
    exact ⟨(x,y),Prod.ext u w,Prod.ext v z⟩

/-- A block supplies the types of the formal binder names. -/
abbrev Block := World

def World.add (S : World) (X : Block) : World :=
  ⟨Sum S.Name X.Name,S.names.sum X.names,Sum.elim S.ty X.ty⟩

def old (S : World) (X : Block) : Map S (S.add X) :=
  ⟨Sum.inl,fun _ _ e => Sum.inl.inj e,fun _ => rfl⟩

def Map.add (f : Map S T) (X : Block) : Map (S.add X) (T.add X) where
  act := Sum.map f.act (fun x => x)
  inj := by
    rintro (x|x) (y|y) h <;> simp at h ⊢
    · exact congrArg Sum.inl (f.inj (Sum.inl.inj h))
    · exact congrArg Sum.inr (Sum.inr.inj h)
  typed := by
    rintro (x|x)
    · exact f.typed x
    · rfl

theorem Square.add (sq : Square a b c d) (X : Block) :
    Square (a.add X) (b.add X) (c.add X) (d.add X) := by
  refine ⟨Map.ext _ _ ?_,?_⟩
  · rintro (x|x)
    · exact congrArg Sum.inl (congrArg (fun f => Map.act f x) sq.commute)
    · rfl
  · rintro (l|l) (r|r) e
    · obtain ⟨x,h,k⟩ := sq.common l r (Sum.inl.inj e)
      exact ⟨.inl x,congrArg Sum.inl h,congrArg Sum.inl k⟩
    · cases e
    · cases e
    · cases Sum.inr.inj e
      exact ⟨.inr l,rfl,rfl⟩

theorem old_square (f : Map S T) (X : Block) :
    Square (old S X) f (f.add X) (old T X) := by
  refine ⟨Map.ext _ _ (fun _ => rfl),?_⟩
  rintro (l|l) r e
  · exact ⟨l,rfl,Sum.inl.inj e⟩
  · cases e

def Family.add (F : Family) (X : Block) : Family where
  Obj S := F.Obj (S.add X)
  list S := F.list (S.add X)
  up f := F.up (f.add X)
  inj f := F.inj (f.add X)
  id x := by
    have e (S : World) : (Map.id S).add X = Map.id (S.add X) := by
      apply Map.ext; rintro (_|_) <;> rfl
    rw [e,F.id]
  seq f g x := by
    have e : (f.seq g).add X = (f.add X).seq (g.add X) := by
      apply Map.ext; rintro (_|_) <;> rfl
    rw [e,F.seq]
  common sq := F.common (sq.add X)

end P15.Diagrams
