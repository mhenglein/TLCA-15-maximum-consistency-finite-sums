import P15.Decoder
import P15.Colours

/-! A finite diagram with all bounded one-name extensions. A name
    selects bits that distinguish a bounded set of earlier names.
    Its colour is one complete diagram on a fixed finite world of
    typed distinguishing vectors plus reserved slots for itself. -/
namespace P15.Diagrams
open Coordinates Colours
variable {S U : World} {F : Family} {k n : Nat} {A : Ty}

def Small (S : World) (k : Nat) :=
  ∃ n, n ≤ k ∧ ∃ xs : Fin n → S.Name, Function.Injective xs ∧ ∀ x, ∃ i, xs i = x

def Universal (F : Family) (T : World) (k : Nat) (d : Bits F U) :=
  ∀ {S : World}, Small S k → ∀ (f : Map S U) (a : T.Name)
    (r : Bits F (S.add (oneName (T.ty a)))),
    r ∘ F.up (old S (oneName (T.ty a))) = d ∘ F.up f →
    ∃ g : Map (S.add (oneName (T.ty a))) U,
      (old S (oneName (T.ty a))).seq g = f ∧ d ∘ F.up g = r

def snoc (f : Map S U) (x : U.Name) (h : U.ty x = A)
    (fresh : ∀ y, x ≠ f.act y) : Map (S.add (oneName A)) U where
  act := Sum.elim f.act (fun _ => x)
  inj := by
    rintro (a|⟨⟩) (b|⟨⟩) e
    · exact congrArg Sum.inl (f.inj e)
    · exact False.elim (fresh a e.symm)
    · exact False.elim (fresh b e)
    · rfl
  typed := by
    rintro (a|⟨⟩)
    · exact f.typed a
    · exact h

theorem old_snoc (f : Map S U) (x : U.Name) (h : U.ty x = A)
    (fresh : ∀ y, x ≠ f.act y) :
    (old S (oneName A)).seq (snoc f x h fresh) = f :=
  Map.ext _ _ (fun _ => rfl)

namespace Network
variable (F : Family) (T : World) (k : Nat)

def slotsOf : World :=
  ⟨T.Name × Sum Unit (View k), T.names.prod (Listing.unit.sum (views k)),
    fun x => T.ty x.1⟩

abbrev Palette := Bits F (slotsOf T k)
def palette : Listing (Palette F T k) := (F.list (slotsOf T k)).arr bool

abbrev Node := Vertex k T.Name (Palette F T k)
def net : World :=
  ⟨Node F T k,vertices k T.names (palette F T k),fun x => T.ty x.1.1⟩

abbrev Choices := Slots k → Coordinates.Bits (Info k T.Name (Palette F T k)) (Slots k)

def look (b : Choices F T k) (v : Node F T k) :=
  view (info k T.names (palette F T k)) (slots k) b v

def address (v w : Node F T k) : (slotsOf T k).Name :=
  letI : DecidableEq (Node F T k) := (net F T k).names.eq
  (w.1.1, if v = w then .inl () else .inr (look F T k v.2 w))

def decWin (v w : Node F T k) : Decidable (Dominates v w) := by
  letI := (marks k).eq
  have ex : Decidable (∃ i, targets v i = label w) := by
    if h : ∃ i ∈ List.finRange k, targets v i = label w then
      exact isTrue (by obtain ⟨i,_,e⟩ := h; exact ⟨i,e⟩)
    else exact isFalse (fun ⟨i,j⟩ => h ⟨i,List.mem_finRange i,j⟩)
  letI := ex
  letI := (finite k).allDec (fun i => targets w i ≠ label v)
  unfold Dominates
  exact inferInstance

def reader : Decoder F (net F T k) (slotsOf T k) where
  wins := Dominates
  dec := decWin F T k
  asymm := asymmetric
  code := address F T k
  typed _ _ := rfl
  read v := v.1.2.2.2 (fun _ => false)

theorem choose (f : Map S (net F T k)) (h : Small S k) :
    ∃ b : Choices F T k, Function.Injective (look F T k b ∘ f.act) ∧
      ∀ (a : T.Name) (p : Palette F T k), ∃ v : Node F T k,
        v.2 = b ∧ v.1.1 = a ∧ (reader F T k).read v = p ∧
        ∀ x, Dominates v (f.act x) := by
  obtain ⟨m,u,xs,i,c⟩ := h
  let ys := f.act ∘ xs
  obtain ⟨b,s⟩ := Coordinates.separate (info k T.names (palette F T k)) u ys (f.inj.comp i)
  refine ⟨b,?_,?_⟩
  · intro x y e
    obtain ⟨j,rfl⟩ := c x
    obtain ⟨l,rfl⟩ := c y
    exact congrArg xs (s (a₁ := j) (a₂ := l) e)
  · intro a p
    let v : Node F T k := ((a,other ys,aim ys,fun _ => p),b)
    refine ⟨v,rfl,rfl,rfl,?_⟩
    intro x
    obtain ⟨j,rfl⟩ := c x
    constructor
    · exact ⟨j.castLE u,by change aim ys _ = _; simp [aim,j.isLt,ys]⟩
    · exact fun t => Ne.symm ((Colours.different u ys j).2 t)

def template (f : Map S (net F T k)) (b : Choices F T k)
    (h : Function.Injective (look F T k b ∘ f.act)) (a : T.Name) :
    Map (S.add (oneName (T.ty a))) (slotsOf T k) :=
  snoc ⟨fun x => ((f.act x).1.1,.inr (look F T k b (f.act x))),
    fun _ _ e => h (Sum.inr.inj (congrArg Prod.snd e)),f.typed⟩
    (a,.inl ()) rfl (by intro x e; cases e)

theorem extend {d : Bits F (net F T k)}
    (ok : ∀ x, (reader F T k).Obeys x (d x)) : Universal F T k d := by
  intro S small f a r same
  obtain ⟨b,h,u⟩ := choose F T k f small
  let l := template F T k f b h a
  obtain ⟨p,c⟩ := extend_bits (F.list _) (F.list _) (F.up l) (F.inj l) r
  obtain ⟨v,s,t,w,z⟩ := u a p
  let g := snoc (A := T.ty a) f v (congrArg T.ty t) (fun y => Colours.fresh (z y))
  have eq : (old S (oneName (T.ty a))).seq g = f := old_snoc _ _ _ _
  have e : (reader F T k).code v ∘ g.act = l.act := by
    funext x
    rcases x with x|⟨⟩
    · change address F T k v (f.act x) = (_, .inr (look F T k b (f.act x)))
      unfold address
      erw [if_neg (Colours.fresh (z x)),s]
    · change address F T k v v = (a,.inl ())
      unfold address
      erw [if_pos rfl,t]
  have run : (reader F T k).Works v g := by
    constructor
    · rintro (x|⟨⟩) ne
      · exact z x
      · exact False.elim (ne rfl)
    · rw [e]
      exact l.inj
  have j : (reader F T k).project v g run = l := Map.ext _ _ (congrFun e)
  refine ⟨g,eq,?_⟩
  funext x
  change d (F.up g x) = r x
  rcases present_or_new F S (oneName (T.ty a)) x with ⟨y,rfl⟩|m
  · rw [← F.seq,eq]
    exact (congrFun same y).symm
  · have need : Needs F (F.up g x) v := needs_new g m
    rw [ok _ g v x rfl need run,j,w]
    exact congrFun c x

theorem universal : ∃ d : Bits F (net F T k), Universal F T k d := by
  obtain ⟨d,o⟩ := (reader F T k).assemble
  exact ⟨d,extend F T k o⟩

end Network
end P15.Diagrams
