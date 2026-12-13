import P15.Amalgamation

/-! Least sets of names for keys or tables. A list of names
    (for example, just z) may be required on every face. -/
namespace P15.Diagrams
variable {I L R U S T : World} {F : Family}

def Hits (f : Map S T) (x : T.Name) := ∃ y, f.act y = x
def Keeps (f : Map S T) (xs : List T.Name) := ∀ x ∈ xs, Hits f x
def Carries (F : Family) (f : Map S T) (x : F.Obj T) := ∃ y, F.up f y = x

def Least (F : Family) (xs : List T.Name) (x : F.Obj T) (f : Map S T) :=
  Carries F f x ∧ Keeps f xs ∧
    ∀ ⦃R⦄ (g : Map R T), Carries F g x → Keeps g xs → ∀ y, Hits g (f.act y)

def without (S : World) (x : S.Name) : World :=
  letI := S.names.eq
  ⟨{y : S.Name // y ≠ x},part S.names (fun y => y ≠ x),fun y => S.ty y.val⟩

def skip (S : World) (x : S.Name) : Map (without S x) S :=
  ⟨fun y => y.val,fun _ _ e => Subtype.ext e,fun _ => rfl⟩

def avoid (g : Map R S) (x : S.Name) (h : ∀ y, g.act y ≠ x) : Map R (without S x) :=
  ⟨fun y => ⟨g.act y,h y⟩,fun _ _ e => g.inj (congrArg Subtype.val e),g.typed⟩

theorem keep_meet {f : Map L U} {g : Map R U} {xs : List U.Name}
    (h : Keeps f xs) (k : Keeps g xs) : Keeps ((left f g).seq f) xs := by
  intro x v
  obtain ⟨l,p⟩ := h x v
  obtain ⟨r,q⟩ := k x v
  exact ⟨⟨(l,r),p.trans q.symm⟩,p⟩

theorem carry_meet {f : Map L U} {g : Map R U} {x : F.Obj U}
    (h : Carries F f x) (k : Carries F g x) : Carries F ((left f g).seq f) x := by
  obtain ⟨l,p⟩ := h
  obtain ⟨r,q⟩ := k
  obtain ⟨i,t,_⟩ := F.common (meet_square f g) l r (p.trans q.symm)
  exact ⟨i,by rw [F.seq,t,p]⟩

theorem least (F : Family) (S : World) (xs : List S.Name) (x : F.Obj S) :
    ∃ (T : World) (f : Map T S), Least F xs x f := by
  letI := S.names.eq
  have loop (ys : List S.Name) :
      ∃ (T : World) (f : Map T S), Carries F f x ∧ Keeps f xs ∧
        ∀ ⦃R⦄ (g : Map R S), Carries F g x → Keeps g xs →
          ∀ y, f.act y ∈ ys → Hits g (f.act y) := by
    induction ys with
    | nil =>
      exact ⟨S,Map.id S,⟨x,F.id x⟩,fun y _ => ⟨y,rfl⟩,
        fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
    | cons y ys ih =>
      obtain ⟨T,f,c,k,u⟩ := ih
      by_cases v : y ∈ xs
      · refine ⟨T,f,c,k,?_⟩
        intro R g a b z r
        rcases List.mem_cons.mp r with e | h
        · exact e.symm ▸ b y v
        · exact u g a b z h
      rcases search (F.list (without S y)) (F.list S) (F.up (skip S y)) x with p | p
      · have l : Keeps (skip S y) xs := fun t h => ⟨⟨t,fun e => v (e ▸ h)⟩,rfl⟩
        refine ⟨_,_,carry_meet (F := F) c (g := skip S y) p,keep_meet k l,?_⟩
        intro R g a b z r
        rcases List.mem_cons.mp r with e | h
        · exact False.elim (z.val.2.property (z.property.symm.trans e))
        · exact u g a b z.val.1 h
      · refine ⟨T,f,c,k,?_⟩
        intro R g a b z r
        rcases List.mem_cons.mp r with e | h
        · rw [e]
          rcases search R.names S.names g.act y with w | w
          · exact w
          · obtain ⟨t,rfl⟩ := a
            exact False.elim (p (F.up (avoid g y w) t)
              ((F.seq _ _ _).symm.trans (congrArg (fun m => F.up m t)
                (Map.ext _ _ (fun _ => rfl)))))
        · exact u g a b z h
  obtain ⟨T,f,c,k,u⟩ := loop S.names.elems
  exact ⟨T,f,c,k,fun _ g a b y => u g a b y (S.names.covers _)⟩

theorem Least.map {G : Family} {xs : List S.Name} {x : F.Obj S} {f : Map I S}
    (h : Least F xs x f) (p : Link F G) (g : Map S U) :
    Least G (xs.map g.act) (p.app U (F.up g x)) (f.seq g) := by
  obtain ⟨⟨y,rfl⟩,c,k⟩ := h
  refine ⟨⟨p.app I y,?_⟩,?_,?_⟩
  · rw [← p.natural,F.seq]
  · intro t a
    obtain ⟨z,b,rfl⟩ := List.mem_map.mp a
    obtain ⟨u,rfl⟩ := c z b
    exact ⟨u,rfl⟩
  · intro R d a b z
    obtain ⟨v,e⟩ := a
    obtain ⟨w,j,_⟩ := p.common d _ v e.symm
    obtain ⟨l,q,_⟩ := F.common (meet_square g d) _ w j.symm
    have u : Keeps (left g d) xs := by
      intro t m
      obtain ⟨r,o⟩ := b (g.act t) (List.mem_map.mpr ⟨t,m,rfl⟩)
      exact ⟨⟨(t,r),o.symm⟩,rfl⟩
    obtain ⟨i,m⟩ := k (left g d) ⟨l,q⟩ u z
    exact ⟨i.val.2,i.property.symm.trans (congrArg g.act m)⟩

end P15.Diagrams
