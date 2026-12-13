import P15.Simpson

/-! The finite-set instance in Simpson's statement. Finiteness is a
    proposition. No enumeration is selected as part of an object. -/
namespace P15
universe u v

theorem nodup_cover {X : Type} [DecidableEq X] (xs : List X) :
    ∃ ys : List X, ys.Nodup ∧ ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => exact ⟨[],.nil,fun _ e => e⟩
  | cons a xs ih =>
    obtain ⟨ys,d,m⟩ := ih
    by_cases h : a ∈ ys
    · exact ⟨ys,d,fun _ e => (List.mem_cons.mp e).elim (fun p => p.symm ▸ h) (m _)⟩
    · refine ⟨a :: ys,List.nodup_cons.mpr ⟨h,d⟩,?_⟩
      exact fun _ e => List.mem_cons.mpr ((List.mem_cons.mp e).imp_right (m _))

/-- Exactly the types in bijection with a finite ordinal, including
    zero. The bijection is only asserted to exist. -/
theorem listing_iff_bijection (X : Type) : Nonempty (Listing X) ↔
    ∃ (n : Nat) (f : X → Fin n) (g : Fin n → X),
      (∀ x, g (f x) = x) ∧ (∀ i, f (g i) = i) := by
  constructor
  · rintro ⟨a⟩
    letI := a.eq
    obtain ⟨ys,d,m⟩ := nodup_cover a.elems
    have b (x : X) : ys.idxOf x < ys.length := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (m x (a.covers x))
      rw [List.get_eq_getElem,d.idxOf_getElem]
      exact i.isLt
    exact ⟨ys.length,fun x => ⟨ys.idxOf x,b x⟩,ys.get,
      fun x => List.getElem_idxOf (b x),fun i => Fin.ext (d.idxOf_getElem _ i.isLt)⟩
  · rintro ⟨n,f,g,l,_⟩
    refine ⟨⟨(List.finRange n).map g,fun x => List.mem_map.mpr ⟨f x,List.mem_finRange _,l x⟩,?_⟩⟩
    intro x y
    exact if h : f x = f y then isTrue ((l x).symm.trans ((congrArg g h).trans (l y)))
      else isFalse (fun p => h (congrArg f p))

theorem combineListings {X Y Z : Type} (f : Listing X → Listing Y → Listing Z)
    (a : Nonempty (Listing X)) (b : Nonempty (Listing Y)) : Nonempty (Listing Z) := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  exact ⟨f x y⟩

def finiteSets : BCCC.{1,0} where
  Obj := {X : Type // Nonempty (Listing X)}
  Hom X Y := X.val → Y.val
  id := fun x => x
  seq f g := fun x => g (f x)
  id_seq _ := rfl
  seq_id _ := rfl
  assoc _ _ _ := rfl
  one := ⟨Unit,⟨.unit⟩⟩
  terminal := fun _ => ()
  terminal_ext f g := funext fun x => Subsingleton.elim (f x) (g x)
  zero := ⟨Empty,⟨.empty⟩⟩
  initial := Empty.elim
  initial_ext _ _ := funext fun x => Empty.elim x
  prod X Y := ⟨X.val × Y.val,combineListings Listing.prod X.property Y.property⟩
  fst := Prod.fst
  snd := Prod.snd
  pair f g := fun x => (f x,g x)
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_eta _ := rfl
  sum X Y := ⟨Sum X.val Y.val,combineListings Listing.sum X.property Y.property⟩
  inl := Sum.inl
  inr := Sum.inr
  copair := Sum.elim
  inl_copair _ _ := rfl
  inr_copair _ _ := rfl
  copair_eta _ := by
    funext x
    cases x <;> rfl
  arr X Y := ⟨X.val → Y.val,combineListings Listing.arr X.property Y.property⟩
  ev := fun p => p.1 p.2
  curry f := fun x y => f (x,y)
  curry_beta _ := rfl
  curry_eta _ := rfl

theorem finiteSets_nonThin : ¬ finiteSets.Thin := by
  intro h
  have e : (Sum.inl : Unit → Sum Unit Unit) = Sum.inr :=
    h finiteSets.one (finiteSets.sum finiteSets.one finiteSets.one) finiteSets.inl finiteSets.inr
  cases congrFun e ()

theorem finiteSets_exact : finiteSets.Valid = Categorical.{u,v} :=
  finiteSets.exact_theory finiteSets_nonThin

/-- Arbitrary finite carriers and valuations at closed type codes
    give the same relation on open terms. -/
theorem finiteSets_ground : finiteSets.Valid = FiniteEq := by
  rw [finiteSets.completeness finiteSets_nonThin]
  funext Γ A s t
  apply propext
  exact ⟨fun e => eta_finite e, fun e => Diagrams.fullMaximum.2 _ finite_candidate e⟩

end P15
