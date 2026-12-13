/-! A bicartesian closed category with chosen structure. The object
    and arrow universes are independent. The fields refer only to
    arrows and universal properties, never to terms or conversions. -/
namespace P15

-- The two levels occur together in the sort of the bundled category.
set_option linter.checkUnivs false in
structure BCCC where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : {X : Obj} → Hom X X
  seq : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_seq : ∀ {X Y} (f : Hom X Y), seq id f = f
  seq_id : ∀ {X Y} (f : Hom X Y), seq f id = f
  assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    seq (seq f g) h = seq f (seq g h)

  one : Obj
  terminal : {X : Obj} → Hom X one
  terminal_ext : ∀ {X} (f g : Hom X one), f = g
  zero : Obj
  initial : {X : Obj} → Hom zero X
  initial_ext : ∀ {X} (f g : Hom zero X), f = g

  prod : Obj → Obj → Obj
  fst : {A B : Obj} → Hom (prod A B) A
  snd : {A B : Obj} → Hom (prod A B) B
  pair : {X A B : Obj} → Hom X A → Hom X B → Hom X (prod A B)
  pair_fst : ∀ {X A B} (f : Hom X A) (g : Hom X B), seq (pair f g) fst = f
  pair_snd : ∀ {X A B} (f : Hom X A) (g : Hom X B), seq (pair f g) snd = g
  pair_eta : ∀ {X A B} (f : Hom X (prod A B)), pair (seq f fst) (seq f snd) = f

  sum : Obj → Obj → Obj
  inl : {A B : Obj} → Hom A (sum A B)
  inr : {A B : Obj} → Hom B (sum A B)
  copair : {A B X : Obj} → Hom A X → Hom B X → Hom (sum A B) X
  inl_copair : ∀ {A B X} (f : Hom A X) (g : Hom B X), seq inl (copair f g) = f
  inr_copair : ∀ {A B X} (f : Hom A X) (g : Hom B X), seq inr (copair f g) = g
  copair_eta : ∀ {A B X} (f : Hom (sum A B) X), copair (seq inl f) (seq inr f) = f

  arr : Obj → Obj → Obj
  ev : {A B : Obj} → Hom (prod (arr A B) A) B
  curry : {X A B : Obj} → Hom (prod X A) B → Hom X (arr A B)
  curry_beta : ∀ {X A B} (f : Hom (prod X A) B),
    seq (pair (seq fst (curry f)) snd) ev = f
  curry_eta : ∀ {X A B} (g : Hom X (arr A B)),
    curry (seq (pair (seq fst g) snd) ev) = g

/-- A preorder has at most one arrow between each pair of objects. -/
def BCCC.Thin (C : BCCC) : Prop := ∀ X Y (f g : C.Hom X Y), f = g

end P15
