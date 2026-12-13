import P15.HeadEquality

/-! Split on one representative of each Boolean key. These finite
    splits suffice for all calls, including ones that use the same
    variable in the head and in its arguments. -/
namespace P15.Diagrams
open Tm SyntaxRel LongForms
open Tracking (Below thenAt elseAt)
variable {Γ Δ : Cx} {S : World} {A B : Ty} {n : Nat}
variable {e : Env Γ S} {d : Diagram n S} {p q : Tm Γ two} {s t : Tm Γ A}

structure Naming (e : Env Γ S) : Prop where
  onto : Onto e
  faithful : Faithful e
  simple : AllSimple S

theorem Naming.push (h : Naming e) (a : Simple A) : Naming (e.push A) :=
  ⟨h.onto.push A, h.faithful.push A, h.simple.add a⟩

def tagOf (b : Bool) : Tm Γ two := if b then yes else no

theorem conflict {x y : Bool} (ne : x ≠ y)
    (h : Tracking.Along p (tagOf x) (tagOf y)) (s t : Tm Γ A) : Tracking.Along p s t := by
  cases x <;> cases y
  · exact False.elim (ne rfl)
  · exact h.symm.impossible s t
  · exact h.impossible s t
  · exact False.elim (ne rfl)

def Realizes (e : Env Γ S) (d : Diagram n S) (p : Tm Γ two) :=
  ∀ {z : Tm Γ two} (a : Ranked n true z), Tracking.Along p z (tagOf (d (a.read e d two ())))

theorem Realizes.restrict (h : Realizes e d p) (b : Below q p) : Realizes e d q :=
  fun {_} a => (h a).restrict b

theorem Realizes.down {D : Diagram (n+1) S} (h : Realizes e D p) : Realizes e (cut D) p := by
  intro z a
  have g : cut D (a.read e (cut D) two ()) = D (a.raise.read e D two ()) :=
    congrArg D (a.read_raise e D two ())
  rw [g]
  exact h a.raise

def ExactAt (e : Env Γ S) (d : Diagram n S) (p : Tm Γ two) :=
  ∀ {A} {s t : Tm Γ A} (i : Ranked n false s) (j : Ranked n false t),
    i.read e d = j.read e d → Tracking.Along p s t

def Sound (n : Nat) := ∀ {Γ : Cx} {S : World} {e : Env Γ S}, Naming e →
  ∀ {d : Diagram n S} {p}, Realizes e d p → ExactAt e d p

def CoverAll (n : Nat) := ∀ {Γ : Cx} {S : World} {e : Env Γ S}, Naming e →
  ∀ {A} {s t : Tm Γ A} {p}, (∀ q (d : Diagram n S), Below q p →
    Realizes e d q → Tracking.Along q s t) → Tracking.Along p s t

def Chosen (e : Env Γ S) (p : Tm Γ two) (k : (keys n two).Obj S) (b : Bool) :=
  ∃ (z : Tm Γ two) (a : Ranked n true z), (∀ d, a.read e d two () = k) ∧
    Tracking.Along p z (tagOf b)

theorem Chosen.answer {k : (keys n two).Obj S} {b} {z : Tm Γ two}
    (h : Chosen e p k b) (w : Naming e) (l : Lower e d p)
    (a : Ranked n true z) (g : a.read e d two () = k) : Tracking.Along p z (tagOf b) := by
  obtain ⟨_,i,r,u⟩ := h
  exact (same_call w.faithful l (.inr rfl) a i () (g.trans (r d).symm)).trans u

theorem split_keys (w : Naming e) (ks : List ((keys n two).Obj S))
    (h : ∀ q, Below q p → (∀ k ∈ ks, ∃ b, Chosen e q k b) → Tracking.Along q s t) :
    Tracking.Along p s t := by
  induction ks generalizing p with
  | nil => exact h p (Below.le p) (by intro _ m; cases m)
  | cons k ks ih =>
    obtain ⟨z,a,r⟩ := uniform n w.onto w.simple two (.inr rfl) () k
    have go (u : Tm Γ two) (g : Below u p) (b : Bool) (v : Tracking.Along u z (tagOf b)) :
        Tracking.Along u s t := by
      apply ih
      intro q l f
      apply h q (g.restrict l)
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨b,z,a,r,v.restrict l⟩
      · exact f _ m
    exact Tracking.Along.cases
      (go (thenAt p z) ((Below.le p).branchL z) true (.litL p z))
      (go (elseAt p z) ((Below.le p).branchR z) false (.litR p z))

theorem sample (w : Naming e)
    (h : ∀ q (d : Diagram n S), Below q p → (∀ k, Chosen e q k (d k)) →
      Tracking.Along q s t) : Tracking.Along p s t := by
  let f := (keys n two).list S
  apply split_keys w f.elems
  intro q b l
  obtain ⟨d,a⟩ := Descent.gather (Y := fun _ => Bool) f (Chosen e q)
    (fun k => l k (f.covers k))
  exact h q d b a

theorem realize_answers (w : Naming e) (l : Lower e d p)
    (h : ∀ k, Chosen e p k (d k)) : Realizes e d p :=
  fun {_} a => (h _).answer w l a rfl

theorem lower_zero {d : Diagram 0 S} : Lower e d p := by
  intro _ _ _ _ h
  exact False.elim h

theorem lower_succ (ih : Sound n) (w : Naming e) {D : Diagram (n+1) S}
    (h : Realizes e (cut D) p) : Lower e D p := by
  intro A s t v a b
  obtain ⟨i,r⟩ := a
  obtain ⟨j,g⟩ := b
  exact ih w h i j (r.trans g.symm)

theorem cover_zero : CoverAll 0 := by
  intro _ _ e w _ _ _ _ h
  apply sample (n := 0) w
  exact fun _ _ l b => h _ _ l (realize_answers w lower_zero b)

theorem cover_succ (cover : CoverAll n) (ih : Sound n) : CoverAll (n+1) := by
  intro Γ S e w A s t p h
  apply cover w
  intro u a g r
  apply sample (n := n+1) w
  intro q d b v
  have l : Realizes e a q := r.restrict b
  letI := (((keys n two).list S).arr Coordinates.bool).eq
  by_cases f : cut d = a
  · subst a
    exact h q d (g.restrict b) (realize_answers w (lower_succ ih w l) v)
  obtain ⟨k,m⟩ := differ ((keys n two).list S) Coordinates.bool _ _ f
  obtain ⟨z,i,y⟩ := uniform n w.onto w.simple two (.inr rfl) () k
  have low := l i
  rw [y] at low
  -- The sampled bits may disagree with the lower diagram. Compare
  -- calls at an auxiliary extension of the latter, without using d.
  obtain ⟨D,o⟩ := extend_bits ((keys n two).list S) ((keys (n+1) two).list S)
    ((step n two).app S) ((step n two).inj S) a
  have ext : Realizes e (cut D) q := by rw [cut,o]; exact l
  have eq : i.raise.read e D two () = (step n two).app S k := by
    exact (i.read_raise e D two ()).symm.trans (congrArg _ (y _))
  have high := (v _).answer w (lower_succ ih w ext) i.raise eq
  exact conflict m (high.symm.trans low) s t

end P15.Diagrams
