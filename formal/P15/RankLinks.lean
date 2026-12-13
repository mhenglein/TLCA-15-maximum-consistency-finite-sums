import P15.Cubes

/-! A rank embedding preserves all names. If a key lifted from
    below is also supported on a smaller set of names, it already
    has that support below. This is the mixed intersection law. -/
namespace P15.Diagrams

structure Link (F G : Family) where
  app : ∀ S, F.Obj S → G.Obj S
  inj : ∀ S, Function.Injective (app S)
  natural : ∀ {S T} (f : Map S T) x, app T (F.up f x) = G.up f (app S x)
  common : ∀ {S T} (f : Map S T), Shared (F.up f) (app S) (app T) (G.up f)

variable {F G H K : Family}

def Link.id (F : Family) : Link F F where
  app _ x := x
  inj _ := fun _ _ e => e
  natural _ _ := rfl
  common _ _ x h := ⟨x,h.symm,rfl⟩

def Link.empty (F : Family) : Link (Family.const Listing.empty) F where
  app _ x := nomatch x
  inj _ := fun x => nomatch x
  natural _ x := nomatch x
  common _ x := nomatch x

def Link.seq (p : Link F G) (q : Link G H) : Link F H where
  app S x := q.app S (p.app S x)
  inj S := fun _ _ e => p.inj S (q.inj S e)
  natural f x := by rw [p.natural,q.natural]
  common f := by
    intro l r e
    obtain ⟨m,h,k⟩ := q.common f _ r e
    obtain ⟨i,a,b⟩ := p.common f l m h.symm
    exact ⟨i,a,(congrArg _ b).trans k⟩

def Link.pair (p : Link F G) (q : Link H K) : Link (F.pair H) (G.pair K) where
  app S x := (p.app S x.1,q.app S x.2)
  inj S := by
    intro x y e
    exact Prod.ext (p.inj S (congrArg Prod.fst e)) (q.inj S (congrArg Prod.snd e))
  natural f x := Prod.ext (p.natural f x.1) (q.natural f x.2)
  common f := by
    intro l r e
    obtain ⟨x,u,v⟩ := p.common f l.1 r.1 (congrArg Prod.fst e)
    obtain ⟨y,w,z⟩ := q.common f l.2 r.2 (congrArg Prod.snd e)
    exact ⟨(x,y),Prod.ext u w,Prod.ext v z⟩

def Link.add (p : Link F G) (X : Block) : Link (F.add X) (G.add X) where
  app S := p.app (S.add X)
  inj S := p.inj (S.add X)
  natural f := p.natural (f.add X)
  common f := p.common (f.add X)

theorem Link.new_iff (p : Link F G) (S : World) (X : Block) (x : F.Obj (S.add X)) :
    New G S X (p.app (S.add X) x) ↔ New F S X x := by
  constructor
  · intro u y e
    exact u (p.app S y) ((p.natural (old S X) y).symm.trans (congrArg _ e))
  · intro u y e
    obtain ⟨i,h,_⟩ := p.common (old S X) x y e.symm
    exact u i h

def Link.fresh (p : Link F G) (X : Block) : Link (F.fresh X) (G.fresh X) where
  app S x := ⟨p.app (S.add X) x.val,(p.new_iff S X x.val).mpr x.property⟩
  inj S := fun _ _ h => Subtype.ext (p.inj _ (congrArg Subtype.val h))
  natural f x := Subtype.ext (p.natural (f.add X) x.val)
  common := by
    intro S T f l r e
    obtain ⟨x,u,v⟩ := p.common (f.add X) l.val r.val (congrArg Subtype.val e)
    have h := (Diagrams.new_iff F f X x).mp (u.symm ▸ l.property)
    exact ⟨⟨x,h⟩,Subtype.ext u,Subtype.ext v⟩

def Link.tables (p : Link F G) (q : Link H K) : Link (F.tables H) (G.tables K) where
  app S := lift (p.app S) (q.app S)
  inj S := lift_inj (F.list S) (G.list S) (p.inj S) (q.inj S)
  natural := by
    intro S T f x
    funext v
    change q.app T (H.up f (x ((v ∘ p.app T) ∘ F.up f))) =
      K.up f (q.app S (x ((v ∘ G.up f) ∘ p.app S)))
    have h : (v ∘ p.app T) ∘ F.up f = (v ∘ G.up f) ∘ p.app S :=
      funext (fun y => congrArg v (p.natural f y))
    rw [q.natural,h]
  common := by
    intro S T f
    exact lift_shared (F.list S) (F.list T) (G.list S) (G.list T)
      (F.inj f) (p.inj S) (p.inj T) (G.inj f)
      (H.inj f) (q.inj S) (q.inj T) (K.inj f) (p.common f) (q.common f)

theorem Link.attach (p : Link F G) (S : World) (X : Block)
    (v : Bits G S) (w : Bits (G.fresh X) S) :
    Diagrams.attach G S X v w ∘ p.app (S.add X) =
      Diagrams.attach F S X (v ∘ p.app S) (w ∘ (p.fresh X).app S) := by
  funext x
  rw [Function.comp_apply]
  rcases present_or_new F S X x with ⟨y,rfl⟩|h
  · rw [p.natural (old S X),attach_old,attach_old]
    rfl
  · let z : (F.fresh X).Obj S := ⟨x,h⟩
    exact (attach_new G S X v w ((p.fresh X).app S z)).trans
      (attach_new F S X (v ∘ p.app S) (w ∘ (p.fresh X).app S) z).symm

end P15.Diagrams
