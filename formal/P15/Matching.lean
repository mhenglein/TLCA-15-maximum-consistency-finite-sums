import P15.UnionFacts

/-! Match a finite semantic value against a local table by testing
    its arguments on fresh names of the universal diagram. -/
namespace P15.Diagrams
open SyntaxRel Transfer
variable {S T U L : World} {m n k : Nat} {Γ : Cx} {A B : Ty} {M : Assignment}

def bitVal (M : Assignment) (b : Bool) : V M two :=
  if b then Sum.inl () else Sum.inr ()

theorem bitVal_inj (M : Assignment) : Function.Injective (bitVal M) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

abbrev Values (U : World) (M : Assignment) := ∀ ⦃A⦄, Typed U A → V M A
abbrev Code (n : Nat) (U : World) (M : Assignment) := (keys n Z).Obj U → V M Z

def lastName (g : Map (S.add (oneName A)) U) : Typed U A :=
  ⟨g.act (.inr ()),g.typed _⟩

def extra (d : Diagram n U) (g : Map (S.add (oneName A)) U) :=
  free (keys n two) S (oneName A) (d ∘ (keys n two).up g)

def Matches (d : Diagram n U) (c : Code n U M) (e : Values U M) :
    (A : Ty) → {S : World} → Map S U → (table (keys n) A).Obj S → V M A → Prop
  | .arr A B, S, f, t, v =>
    ∀ g : Map (S.add (oneName A)) U, (old S (oneName A)).seq g = f →
      Matches d c e B g (t (extra d g)) (v (e (lastName g)))
  | .atom 0, _, f, t, v => v = c ((keys n Z).up f t)
  | .sum .one .one, _, _, t, v => v = bitVal M t
  | _, _, _, _, _ => True

variable {d : Diagram n U} {c : Code n U M} {e : Values U M}
variable {f : Map S U} {t : (table (keys n) A).Obj S} {v : V M A}

theorem extra_map (d : Diagram n U) (a : Map S T) (g : Map (T.add (oneName A)) U) :
    extra d g ∘ ((keys n two).fresh (oneName A)).up a =
      extra d ((a.add (oneName A)).seq g) := by
  funext x
  exact congrArg d ((keys n two).seq _ _ x.val).symm

theorem Matches.lift (h : Matches d c e A f t v) (s : Simple A)
    (a : Map S T) (l : Map T U) (k : a.seq l = f) :
    Matches d c e A l ((table (keys n) A).up a t) v := by
  subst f
  induction s generalizing S T with
  | point =>
    change v = c ((keys n Z).up l ((keys n Z).up a t))
    erw [← Family.seq]
    exact h
  | tag => exact h
  | @arr A B _ _ _ ih =>
    intro g u
    subst l
    let z := (a.add (oneName A)).seq g
    have j : (old S (oneName A)).seq z = a.seq ((old T (oneName A)).seq g) := rfl
    have p := ih (a.add (oneName A)) g (h z j)
    change Matches d c e B g
      ((table (keys n) B).up (a.add (oneName A))
        (t (extra d g ∘ ((keys n two).fresh (oneName A)).up a))) _
    rw [extra_map]
    exact p

theorem Matches.unique (ci : Function.Injective c) (u : Universal (keys n two) T k d)
    (s : Simple A) (a : Domains T A) (b : Small S m) (w : m + arity A ≤ k+1)
    {r : (table (keys n) A).Obj S} (h : Matches d c e A f t v) (j : Matches d c e A f r v) :
    t = r := by
  induction s generalizing S m with
  | point => exact (keys n Z).inj f (ci (h.symm.trans j))
  | tag => exact bitVal_inj M (h.symm.trans j)
  | @arr A B _ _ _ ih =>
    funext q
    rw [arity] at w
    let X := oneName A
    let F := keys n two
    let R := attach F S X (d ∘ F.up f) q
    obtain ⟨g,oldEq,rEq⟩ := u.step (b.mono (by omega)) f a.1 R
      (funext (attach_old F S X _ q))
    have y : extra d g = q := by
      rw [extra,rEq]
      exact funext (attach_new F S X _ q)
    have z := ih a.2 (b.add A) (by omega) (h g oldEq) (j g oldEq)
    rw [y] at z
    exact z

theorem Matches.shared (ci : Function.Injective c) (u : Universal (keys n two) T k d)
    (s : Simple A) (a : Domains T A) (b : Small S m) (b' : Small L m)
    (w : m + m + arity A ≤ k+1) {g : Map L U} {r : (table (keys n) A).Obj L}
    (h : Matches d c e A f t v) (j : Matches d c e A g r v) :
    (table (keys n) A).up f t = (table (keys n) A).up g r := by
  obtain ⟨_,l,p,q,z,hf,hg⟩ := union f g b b'
  have eq := Matches.unique ci u s a z w (h.lift s p l hf) (j.lift s q l hg)
  rw [← hf,← hg,Family.seq,Family.seq,eq]

def AgreeBelow (b : Nat) (e e' : Values U M) :=
  ∀ ⦃A⦄ (x : Typed U A), Samples.height A < b → e x = e' x

theorem Matches.change {e' : Values U M} (h : Matches d c e A f t v)
    (s : Simple A) (b : Samples.height A ≤ k) (w : AgreeBelow k e e') :
    Matches d c e' A f t v := by
  induction s generalizing S with
  | point | tag => exact h
  | @arr A B _ _ _ ih =>
    intro g u
    rw [Samples.height] at b
    rw [← w (lastName g) (by omega)]
    exact ih (h g u) (by omega)

end P15.Diagrams
