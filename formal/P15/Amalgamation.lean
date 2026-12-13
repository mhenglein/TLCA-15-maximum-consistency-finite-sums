import P15.MixedRanks

/-! Simultaneous extension of any finite list of diagram faces.
    Pairwise agreement only needs to be checked on the keys of
    the intersections at the smaller ranks. -/
namespace P15.Diagrams
variable {S T U : World} {n : Nat}

/-- Pairs of typed names that have the same image. -/
def meet (c : Map S U) (d : Map T U) : World :=
  letI := U.names.eq
  ⟨{p : S.Name × T.Name // c.act p.1 = d.act p.2},
    part (S.names.prod T.names) (fun p => c.act p.1 = d.act p.2),fun x => S.ty x.val.1⟩

def left (c : Map S U) (d : Map T U) : Map (meet c d) S where
  act x := x.val.1
  inj := by
    intro x y h
    exact Subtype.ext (Prod.ext h (d.inj
      (x.property.symm.trans ((congrArg c.act h).trans y.property))))
  typed _ := rfl

def right (c : Map S U) (d : Map T U) : Map (meet c d) T where
  act x := x.val.2
  inj := by
    intro x y h
    exact Subtype.ext (Prod.ext (c.inj
      (x.property.trans ((congrArg d.act h).trans y.property.symm))) h)
  typed x := (d.typed x.val.2).symm.trans ((congrArg U.ty x.property.symm).trans (c.typed _))

theorem meet_square (c : Map S U) (d : Map T U) : Square (left c d) (right c d) c d :=
  ⟨Map.ext _ _ (fun x => x.property),fun x y e => ⟨⟨(x,y),e⟩,rfl,rfl⟩⟩

abbrev Key (n : Nat) (U : World) := (keys n two).Obj U

structure Face (n : Nat) (U : World) where
  rank : Nat
  le : rank ≤ n
  src : World
  into : Map src U
  bits : Diagram rank src

namespace Face

def inc (f : Face n U) : Key f.rank f.src → Key n U :=
  (keyTower two).up f.le f.into

def Agree (f g : Face n U) :=
  f.bits ∘ (keyTower two).up (Nat.min_le_left f.rank g.rank) (left f.into g.into) =
    g.bits ∘ (keyTower two).up (Nat.min_le_right f.rank g.rank) (right f.into g.into)

theorem shared {f g : Face n U} (a : Agree f g)
    {x : Key f.rank f.src} {y : Key g.rank g.src} (e : f.inc x = g.inc y) :
    f.bits x = g.bits y := by
  obtain ⟨i,rfl,rfl⟩ := (keyTower two).mixed f.le g.le (meet_square f.into g.into) x y e
  exact congrFun a i

theorem agree_iff (f g : Face n U) : Agree f g ↔
    ∀ x y, f.inc x = g.inc y → f.bits x = g.bits y := by
  refine ⟨fun h _ _ => shared h,?_⟩
  intro h
  funext i
  apply h
  unfold inc
  rw [← Tower.up_seq,← Tower.up_seq,(meet_square f.into g.into).commute]

def Compatible (fs : List (Face n U)) := ∀ f ∈ fs, ∀ g ∈ fs, Agree f g

def Project (d : Diagram n U) (f : Face n U) := d ∘ f.inc = f.bits

def glue (fs : List (Face n U)) : Diagram n U :=
  fun k => fs.any (fun f =>
    push ((keys f.rank two).list f.src) ((keys n two).list U) f.inc f.bits k)

theorem restrict_glue {fs : List (Face n U)} (a : Compatible fs) (f : Face n U) (p : f ∈ fs) :
    Project (glue fs) f := by
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,glue,List.any_eq_true,push_iff]
  constructor
  · rintro ⟨g,q,y,e,b⟩
    exact (shared (a f p g q) e.symm).trans b
  · exact fun h => ⟨f,p,k,rfl,h⟩

theorem extension (fs : List (Face n U)) :
    Compatible fs ↔ ∃ d : Diagram n U, ∀ f ∈ fs, Project d f := by
  constructor
  · exact fun a => ⟨glue fs,restrict_glue a⟩
  · rintro ⟨d,w⟩ f p g q
    apply (agree_iff f g).mpr
    intro x y e
    exact (congrFun (w f p) x).symm.trans ((congrArg d e).trans (congrFun (w g q) y))

end Face
end P15.Diagrams
