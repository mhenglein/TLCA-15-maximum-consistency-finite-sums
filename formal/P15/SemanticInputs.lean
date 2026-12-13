import P15.MatchingSearch

/-! Decode a semantic input into a table when some small context
    matches it. One value cannot demand two different tables. -/
namespace P15.Diagrams
open Transfer SyntaxRel
variable {S U T : World} {A B : Ty} {n s k : Nat} {M : Assignment}
variable {d : Diagram (n+1) U} {c : Code (n+1) U M} {e : Values U M}

abbrev Tab (n : Nat) (A : Ty) (S : World) := (table (keys n) A).Obj S

def Describes (s : Nat) (d : Diagram (n+1) U) (c : Code (n+1) U M) (e : Values U M)
    (A : Ty) (v : V M A) (x : Tab n A U) :=
  ∃ Γ ∈ contexts U s, ∃ (f : Map (namesOf Γ) U) (t : Tab n A (namesOf Γ)),
    Matches d c e A f ((tableMap (step n) A).app _ t) v ∧ (table (keys n) A).up f t = x

abbrev describesDec (m : GroundMap M) (s : Nat) (d : Diagram (n+1) U)
    (c : Code (n+1) U M) (e : Values U M) (a : Simple A) (v : V M A) :
    DecidablePred (Describes s d c e A v) := by
  intro x
  letI := ((table (keys n) A).list U).eq
  letI : DecidablePred (fun Γ => ∃ (f : Map (namesOf Γ) U) (t : Tab n A (namesOf Γ)),
      Matches d c e A f ((tableMap (step n) A).app _ t) v ∧ (table (keys n) A).up f t = x) := by
    intro Γ
    refine exists_dec (maps _ _) _ ?_
    intro f
    refine exists_dec ((table (keys n) A).list _) _ ?_
    intro t
    letI := checkMatch m d c e A a f ((tableMap (step n) A).app _ t) v
    exact inferInstance
  unfold Describes
  exact inferInstance

variable {v : V M A} {x y : Tab n A U}

theorem Describes.unique (ci : Function.Injective c) (u : Universal (keys (n+1) two) T k d)
    (a : Simple A) (o : Domains T A) (w : s + s + arity A ≤ k+1)
    (p : Describes s d c e A v x) (q : Describes s d c e A v y) : x = y := by
  obtain ⟨Γ,h,f,b,r,rfl⟩ := p
  obtain ⟨Δ,j,g,l,z,rfl⟩ := q
  apply (tableMap (step n) A).inj U
  rw [Link.natural, Link.natural]
  exact Matches.shared ci u a o ((names_small Γ).mono (context_length h))
    ((names_small Δ).mono (context_length j)) w r z

theorem Describes.change {e' : Values U M} (a : Simple A) (b : Samples.height A ≤ k)
    (w : AgreeBelow k e e') (h : Describes s d c e A v x) : Describes s d c e' A v x := by
  obtain ⟨Γ,h,f,t,r,rfl⟩ := h
  exact ⟨Γ,h,f,t,r.change a b w,rfl⟩

abbrev HeadFn (n : Nat) (U : World) (A : Ty) := ∀ C, Tail (n+1) U C A → (keys (n+1) C).Obj U

def Takes (s : Nat) (d : Diagram (n+1) U) (c : Code (n+1) U M) (e : Values U M) :
    (A : Ty) → HeadFn n U A → V M A → Prop
  | .arr A B, r, f => ∀ (v : V M A) (x : Tab n A U), Describes s d c e A v x →
    Takes s d c e B (fun C y => r C (x,y)) (f v)
  | .atom 0, r, f => f = c (r Z ())
  | .sum .one .one, r, f => f = bitVal M (d (r two ()))
  | _, _, _ => True

def CanTest (T : World) (s k : Nat) : Ty → Prop
  | .arr A B => Domains T A ∧ s + s + arity A ≤ k+1 ∧ CanTest T s k B
  | _ => True

theorem fallback (v₀ : V M Z) (a : Simple A) : Nonempty (V M A) := by
  induction a with
  | point => exact ⟨v₀⟩
  | tag => exact ⟨Sum.inl ()⟩
  | arr _ _ _ ih =>
    obtain ⟨v⟩ := ih
    exact ⟨fun _ => v⟩

theorem buildHead (m : GroundMap M) (v₀ : V M Z) (ci : Function.Injective c)
    (u : Universal (keys (n+1) two) T k d) (a : Simple A) (w : CanTest T s k A)
    (r : HeadFn n U A) (e : Values U M) : ∃ v, Takes s d c e A r v := by
  induction a with
  | point => exact ⟨_,rfl⟩
  | tag => exact ⟨_,rfl⟩
  | @arr A B a b _ ih =>
    have go (v : V M A) :
        ∃ y : V M B, ∀ t, Describes s d c e A v t →
          Takes s d c e B (fun C z => r C (t,z)) y := by
      cases exists_dec ((table (keys n) A).list U) _ (describesDec m s d c e a v) with
      | isFalse h =>
        obtain ⟨x⟩ := fallback v₀ b
        exact ⟨x,fun t j => False.elim (h ⟨t,j⟩)⟩
      | isTrue h =>
        obtain ⟨t,g⟩ := h
        obtain ⟨y,l⟩ := ih w.2.2 (fun C z => r C (t,z))
        refine ⟨y,?_⟩
        intro t' p
        rw [p.unique ci u a w.1 w.2.1 g]
        exact l
    exact Descent.gather (Y := fun _ => V M B) (present _ (m.ty A)).values _ go

end P15.Diagrams
