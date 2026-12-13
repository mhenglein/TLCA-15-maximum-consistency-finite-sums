import P15.LeastNames

/-! Assemble local instructions on a finite family into one bit
    assignment. A name may answer only on keys that need it.
    It encodes the other names of the face by a partial injection. -/
namespace P15.Diagrams
variable {S T U W : World} {F : Family}

def Needs (F : Family) (x : F.Obj U) (v : U.Name) :=
  ∀ {T : World} (g : Map T U), Carries F g x → Hits g v

theorem prune (g : Map S (T.add (oneName A))) (h : ∀ y, g.act y ≠ .inr ()) :
    ∃ f : Map S T, f.seq (old T (oneName A)) = g := by
  let a : ∀ z : (T.add (oneName A)).Name, z ≠ .inr () → T.Name
    | .inl t, _ => t
    | .inr (), h => False.elim (h rfl)
  have k : ∀ z h, (old T (oneName A)).act (a z h) = z := by
    rintro (t|⟨⟩) h
    · rfl
    · exact False.elim (h rfl)
  refine ⟨⟨fun y => a (g.act y) (h y),
    fun x y e => g.inj ((k _ (h x)).symm.trans ((congrArg _ e).trans (k _ (h y)))),
    fun y => ((old T (oneName A)).typed _).symm.trans
      ((congrArg (T.add (oneName A)).ty (k _ (h y))).trans (g.typed y))⟩, Map.ext _ _ (fun y => k _ (h y))⟩

theorem needs_new (f : Map (S.add (oneName A)) U) {x : F.Obj (S.add (oneName A))}
    (h : New F S (oneName A) x) : Needs F (F.up f x) (f.act (.inr ())) := by
  intro T g r
  obtain ⟨t,e⟩ := r
  obtain ⟨i,a,_⟩ := F.common (meet_square f g) x t e.symm
  rcases search T.names U.names g.act (f.act (.inr ())) with p|p
  · exact p
  have v : ∀ y, (left f g).act y ≠ .inr () := by
    intro y k
    exact p y.val.2 (y.property.symm.trans (congrArg f.act k))
  apply False.elim
  obtain ⟨l,m⟩ := prune _ v
  apply h (F.up l i)
  rw [← F.seq,m,a]

structure Decoder (F : Family) (U W : World) where
  wins : U.Name → U.Name → Prop
  dec : ∀ x y, Decidable (wins x y)
  asymm : ∀ {x y}, wins x y → ¬ wins y x
  code : U.Name → U.Name → W.Name
  typed : ∀ v x, W.ty (code v x) = U.ty x
  read : U.Name → Bits F W

namespace Decoder
variable (D : Decoder F U W)

def Works (v : U.Name) (f : Map S U) :=
  (∀ y, f.act y ≠ v → D.wins v (f.act y)) ∧ Function.Injective (D.code v ∘ f.act)

def check (v : U.Name) (f : Map S U) : Decidable (D.Works v f) := by
  letI := U.names.eq
  letI := W.names.eq
  letI := S.names.eq
  letI := D.dec v
  letI := S.names.allDec (fun y => f.act y ≠ v → D.wins v (f.act y))
  letI : Decidable (Function.Injective (D.code v ∘ f.act)) :=
    @Listing.allDec _ S.names (fun x => ∀ y, D.code v (f.act x) = D.code v (f.act y) → x = y)
      (fun x => S.names.allDec (fun y => D.code v (f.act x) = D.code v (f.act y) → x = y))
  unfold Works
  exact inferInstance

def project (v : U.Name) (f : Map S U) (h : D.Works v f) : Map S W :=
  ⟨D.code v ∘ f.act,h.2,fun x => (D.typed _ _).trans (f.typed x)⟩

def Obeys (x : F.Obj U) (b : Bool) :=
  ∀ {S : World} (f : Map S U) (v : U.Name) (y : F.Obj S),
    F.up f y = x → Needs F x v → ∀ h : D.Works v f, b = D.read v (F.up (D.project v f h) y)

theorem one (x : F.Obj U) : ∃ b, D.Obeys x b := by
  obtain ⟨T,g,l⟩ := least F U [] x
  obtain ⟨z,j⟩ := l.1
  letI := U.names.eq
  letI : DecidablePred (fun i => D.Works (g.act i) g) := fun _ => D.check _ _
  by_cases a : ∃ i ∈ T.names.elems, D.Works (g.act i) g
  · obtain ⟨i,_,w⟩ := a
    refine ⟨D.read (g.act i) (F.up (D.project _ g w) z),?_⟩
    intro S f v y e need good
    obtain ⟨u,k⟩ := need g l.1
    obtain ⟨p,q⟩ := l.2.2 f ⟨y,e⟩ (by intro _ h; cases h) i
    have m : g.act i = v := by
      by_cases t : g.act i = v
      · exact t
      have b := w.1 u (by rw [k]; exact Ne.symm t)
      have c := good.1 p (by rw [q]; exact t)
      rw [k] at b
      rw [q] at c
      exact False.elim (D.asymm b c)
    clear k
    subst v
    apply congrArg (D.read _)
    obtain ⟨r,s,t⟩ := F.common (meet_square g f) z y (j.trans e.symm)
    have p' : (left g f).seq (D.project _ g w) = (right g f).seq (D.project _ f good) :=
      Map.ext _ _ (fun u => congrArg (D.code _) u.property)
    rw [← s,← t,← F.seq,← F.seq,p']
  · refine ⟨false,?_⟩
    intro S f v y e need good
    apply False.elim
    obtain ⟨i,rfl⟩ := need g l.1
    apply a
    refine ⟨i,T.names.covers i,?_,?_⟩
    · intro u h
      obtain ⟨p,q⟩ := l.2.2 f ⟨y,e⟩ (by intro _ h; cases h) u
      rw [← q] at h ⊢
      exact good.1 _ h
    · intro u v' h
      obtain ⟨p,q⟩ := l.2.2 f ⟨y,e⟩ (by intro _ h; cases h) u
      obtain ⟨r,s⟩ := l.2.2 f ⟨y,e⟩ (by intro _ h; cases h) v'
      apply g.inj
      simp only [Function.comp_apply] at h
      rw [← q,← s] at h ⊢
      exact congrArg f.act (good.2 h)

theorem assemble : ∃ d : Bits F U, ∀ x, D.Obeys x (d x) :=
  Descent.gather (Y := fun _ => Bool) (F.list U) D.Obeys D.one

end Decoder
end P15.Diagrams
