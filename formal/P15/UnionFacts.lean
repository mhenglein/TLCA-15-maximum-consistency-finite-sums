import P15.Extensions

/-! Two embeddings with bounded source have a common enlargement
    whose size is at most the sum of their bounds. -/
namespace P15.Diagrams
variable {S T U : World} {m n : Nat} {Γ : Cx} {A : Ty}

theorem Map.factor (f : Map S U) (l : Map T U) (h : ∀ y, Hits l (f.act y)) :
    ∃ g : Map S T, g.seq l = f := by
  obtain ⟨a,b⟩ := Descent.gather (Y := fun _ => T.Name) S.names
    (fun y x => l.act x = f.act y) h
  let g : Map S T := ⟨a,fun x y e =>
    f.inj ((b x).symm.trans ((congrArg l.act e).trans (b y))),fun y =>
    (l.typed _).symm.trans ((congrArg U.ty (b y)).trans (f.typed _))⟩
  exact ⟨g, Map.ext _ _ b⟩

theorem combine (f : Map S U) (sm : Small S m) (xs : List U.Name) :
    ∃ (T : World) (l : Map T U), Small T (m + xs.length) ∧
      (∀ y, Hits l (f.act y)) ∧ Keeps l xs := by
  induction xs with
  | nil => exact ⟨_,f,sm,fun y => ⟨y,rfl⟩,by intro _ h; cases h⟩
  | cons x xs ih =>
    obtain ⟨T,l,b,o,k⟩ := ih
    rw [List.length_cons,← Nat.add_assoc]
    rcases search T.names U.names l.act x with hx|hx
    · exact ⟨_,l,b.mono (Nat.le_succ _),o,
        by intro y h; rcases List.mem_cons.mp h with rfl|e; exact hx; exact k _ e⟩
    let g := snoc l x rfl (fun y => Ne.symm (hx y))
    have stay {z} : Hits l z → Hits g z := by
      rintro ⟨a,rfl⟩
      exact ⟨.inl a,rfl⟩
    refine ⟨_,g,b.add _,fun y => stay (o y),?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨.inr (),rfl⟩
    · exact stay (k y e)

theorem union (f : Map S U) (g : Map T U) (s : Small S m) (t : Small T n) :
    ∃ (L : World) (l : Map L U) (a : Map S L) (b : Map T L),
      Small L (m+n) ∧ a.seq l = f ∧ b.seq l = g := by
  obtain ⟨r,h,xs,_,c⟩ := t
  obtain ⟨L,l,u,q,w⟩ := combine f s (List.ofFn (g.act ∘ xs))
  obtain ⟨a,p⟩ := f.factor l q
  obtain ⟨b,z⟩ := g.factor l (by
    intro y
    obtain ⟨j,rfl⟩ := c y
    exact w _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  rw [List.length_ofFn] at u
  exact ⟨_,l,a,b,u.mono (Nat.add_le_add_left h _),p,z⟩

end P15.Diagrams
