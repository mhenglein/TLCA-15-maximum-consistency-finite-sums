import P15.Bicartesian
import P15.Presentation

/-! A small example in arbitrary object and hom universes. Objects are
    type codes. Arrows are all functions between the associated sets,
    interpreting each atom as empty. Only the object and function
    types are lifted. No equations on terms are used. -/
namespace P15.BCCC
universe u v

def sets : BCCC.{u,v} where
  Obj := ULift.{u} Ty
  Hom X Y := ULift.{v} (D X.down → D Y.down)
  id := ⟨fun x => x⟩
  seq f g := ⟨fun x => g.down (f.down x)⟩
  id_seq _ := rfl
  seq_id _ := rfl
  assoc _ _ _ := rfl
  one := ⟨.one⟩
  terminal := ⟨fun _ => ()⟩
  terminal_ext f g := by
    apply congrArg ULift.up
    funext x
    exact @Subsingleton.elim Unit _ (f.down x) (g.down x)
  zero := ⟨.zero⟩
  initial := ⟨fun x => Empty.elim x⟩
  initial_ext f g := by
    apply congrArg ULift.up
    funext x
    exact Empty.elim x
  prod X Y := ⟨.prod X.down Y.down⟩
  fst := ⟨fun p => p.1⟩
  snd := ⟨fun p => p.2⟩
  pair f g := ⟨fun x => (f.down x,g.down x)⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_eta _ := rfl
  sum X Y := ⟨.sum X.down Y.down⟩
  inl := ⟨Sum.inl⟩
  inr := ⟨Sum.inr⟩
  copair f g := ⟨Sum.elim f.down g.down⟩
  inl_copair _ _ := rfl
  inr_copair _ _ := rfl
  copair_eta f := by
    apply congrArg ULift.up
    funext x
    cases x <;> rfl
  arr X Y := ⟨.arr X.down Y.down⟩
  ev := ⟨fun p => p.1 p.2⟩
  curry f := ⟨fun x y => f.down (x,y)⟩
  curry_beta _ := rfl
  curry_eta _ := rfl

theorem sets_nonThin : ¬ sets.{u,v}.Thin := by
  intro h
  have e : (ULift.up Sum.inl : ULift.{v} (Unit → Sum Unit Unit)) = ULift.up Sum.inr :=
    h sets.one (sets.sum sets.one sets.one) sets.inl sets.inr
  have p : (Sum.inl () : Sum Unit Unit) = Sum.inr () :=
    congrArg (fun f => f.down ()) e
  cases p

end P15.BCCC
