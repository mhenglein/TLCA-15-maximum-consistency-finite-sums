import P15.RankLinks

/-! A key has a typed head name and data indexed by its type.
    Only finitely many types can occur, because the world is finite. -/
namespace P15.Diagrams

abbrev Typed (S : World) (A : Ty) := {x : S.Name // S.ty x = A}

def named (A : Ty) : Family where
  Obj S := Typed S A
  list S := part S.names (fun x => S.ty x = A)
  up f x := ⟨f.act x.val,(f.typed x.val).trans x.property⟩
  inj f := fun _ _ e => Subtype.ext (f.inj (congrArg Subtype.val e))
  id _ := rfl
  seq _ _ _ := rfl
  common := by
    intro I L R U a b c d s l r e
    obtain ⟨x,h,k⟩ := s.common l.val r.val (congrArg Subtype.val e)
    have t : I.ty x = A := (a.typed x).symm.trans ((congrArg L.ty h).trans l.property)
    exact ⟨⟨x,t⟩,Subtype.ext h,Subtype.ext k⟩

variable {F G H K : Ty → Type}

def onTag (f : ∀ A, F A → G A) : Sigma F → Sigma G
  | ⟨A,x⟩ => ⟨A,f A x⟩

theorem tag_inj {f : ∀ A, F A → G A} (h : ∀ A, Function.Injective (f A)) :
    Function.Injective (onTag f) := by
  rintro ⟨A,x⟩ ⟨B,y⟩ e
  have eq : A = B := congrArg Sigma.fst e
  subst B
  exact congrArg (Sigma.mk A) (h A (eq_of_heq (Sigma.mk.inj e).2))

theorem tag_shared {a : ∀ A, F A → G A} {b : ∀ A, F A → H A}
    {c : ∀ A, G A → K A} {d : ∀ A, H A → K A}
    (h : ∀ A, Shared (a A) (b A) (c A) (d A)) :
    Shared (onTag a) (onTag b) (onTag c) (onTag d) := by
  rintro ⟨A,x⟩ ⟨B,y⟩ e
  have eq : A = B := congrArg Sigma.fst e
  subst B
  obtain ⟨i,u,v⟩ := h A x y (eq_of_heq (Sigma.mk.inj e).2)
  exact ⟨⟨A,i⟩,congrArg (Sigma.mk A) u,congrArg (Sigma.mk A) v⟩

abbrev Data (D : Ty → Family) (A : Ty) := (named A).pair (D A)
abbrev Calls (D : Ty → Family) (S : World) := Σ A, (Data D A).Obj S

def callList (D : Ty → Family) (S : World) : Listing (Calls D S) := by
  letI : ∀ A, DecidableEq ((Data D A).Obj S) := fun A => ((Data D A).list S).eq
  refine ⟨S.names.elems.flatMap (fun x =>
    ((Data D (S.ty x)).list S).elems.map (Sigma.mk (S.ty x))),?_,inferInstance⟩
  rintro ⟨A,⟨⟨x,h⟩,v⟩⟩
  subst A
  exact List.mem_flatMap.mpr ⟨x,S.names.covers x,
    List.mem_map.mpr ⟨_,((Data D (S.ty x)).list S).covers (⟨x,rfl⟩,v),rfl⟩⟩

def calls (D : Ty → Family) : Family where
  Obj := Calls D
  list := callList D
  up f := onTag (fun A => (Data D A).up f)
  inj f := tag_inj (fun A => (Data D A).inj f)
  id := by
    rintro S ⟨A,x⟩
    exact congrArg (Sigma.mk A) ((Data D A).id x)
  seq := by
    rintro S T U f g ⟨A,x⟩
    exact congrArg (Sigma.mk A) ((Data D A).seq f g x)
  common s := tag_shared (fun A => (Data D A).common s)

def Link.calls {D E : Ty → Family} (p : ∀ A, Link (D A) (E A)) :
    Link (Diagrams.calls D) (Diagrams.calls E) where
  app S := onTag (fun A => ((Link.id (named A)).pair (p A)).app S)
  inj S := tag_inj (fun A => ((Link.id (named A)).pair (p A)).inj S)
  natural := by
    rintro S T f ⟨A,x⟩
    exact congrArg (Sigma.mk A) (((Link.id (named A)).pair (p A)).natural f x)
  common f := tag_shared (fun A => ((Link.id (named A)).pair (p A)).common f)

end P15.Diagrams
