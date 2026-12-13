import P15.LeastNames

/-! Observe nested tables on a single extension by all binders.
    The initial diagram is fixed. If the tables differ, there is
    one such extension with different final answers. -/
namespace P15.Diagrams
variable {S T U : World} {K J : Ty → Family}

/-- Least supporting maps have the same image, regardless of the
    internal names of the two source worlds. -/
theorem Least.unique {F : Family} {xs : List U.Name} {x : F.Obj U}
    {f : Map S U} {g : Map T U} (p : Least F xs x f) (q : Least F xs x g) (z : U.Name) :
    Hits f z ↔ Hits g z := by
  constructor
  · rintro ⟨y,rfl⟩
    exact p.2.2 g q.1 q.2.1 y
  · rintro ⟨y,rfl⟩
    exact q.2.2 f p.1 p.2.1 y

def finish (S : World) : Ty → World
  | .arr A B => finish (S.add (oneName A)) B
  | _ => S

def embed (S : World) : (A : Ty) → Map S (finish S A)
  | .arr A B => (old S (oneName A)).seq (embed _ B)
  | .atom _ | .one | .zero | .prod _ _ | .sum _ _ => Map.id _

def over {S T : World} (f : Map S T) : (A : Ty) → Map (finish S A) (finish T A)
  | .arr A B => over (f.add (oneName A)) B
  | .atom _ | .one | .zero | .prod _ _ | .sum _ _ => f

theorem over_seq (f : Map S T) (A : Ty) :
    (embed S A).seq (over f A) = f.seq (embed T A) := by
  induction A generalizing S T with
  | arr A B _ h =>
    change (old S (oneName A)).seq ((embed _ B).seq (over (f.add (oneName A)) B)) = _
    rw [h]
    rfl
  | _ => rfl

def endType : Ty → Ty
  | .arr _ B => endType B
  | b => b

abbrev Final (K : Ty → Family) (S : World) (A : Ty) :=
  (outputs K (endType A)).Obj (finish S A)

def probe (K : Ty → Family) (S : World) :
    (A : Ty) → (table K A).Obj S → Bits (K two) (finish S A) → Final K S A
  | .arr A B, t, e =>
    let d := e ∘ (K two).up (embed (S.add (oneName A)) B)
    probe K _ B (t (free (K two) S (oneName A) d)) e
  | .atom _, t, _ | .one, t, _ | .zero, t, _ | .prod _ _, t, _ | .sum _ _, t, _ => t

theorem differ {A B : Type} (l : Listing A) (d : Listing B) (x y : A → B) (h : x ≠ y) :
    ∃ z, x z ≠ y z := by
  letI := d.eq
  have go (xs : List A) : (∀ z ∈ xs, x z = y z) ∨ ∃ z, x z ≠ y z := by
    induction xs with
    | nil => exact .inl (by intro _ p; cases p)
    | cons z zs ih =>
      by_cases e : x z = y z
      · exact ih.imp_left (fun a => List.forall_mem_cons.mpr ⟨e,a⟩)
      · exact .inr ⟨z,e⟩
  exact (go l.elems).resolve_left (fun a => h (funext (fun z => a z (l.covers z))))

theorem separate (K : Ty → Family) (S : World) (A : Ty) (d : Bits (K two) S)
    (x y : (table K A).Obj S) (h : x ≠ y) :
    ∃ e : Bits (K two) (finish S A), e ∘ (K two).up (embed S A) = d ∧
      probe K S A x e ≠ probe K S A y e := by
  induction A generalizing S with
  | arr A B _ ih =>
    let X := oneName A
    let F := K two
    obtain ⟨v,ne⟩ := differ (((F.fresh X).list S).arr Coordinates.bool)
      ((table K B).list (S.add X)) x y h
    obtain ⟨e,r,t⟩ := ih (S.add X) (attach F S X d v) (x v) (y v) ne
    refine ⟨e,?_,?_⟩
    · funext i
      change e ((K two).up ((old S X).seq (embed _ B)) i) = d i
      rw [Family.seq]
      exact (congrFun r (F.up (old S X) i)).trans (attach_old F S X d v i)
    · have k : free F S X (e ∘ F.up (embed (S.add X) B)) = v := by
        rw [r]
        exact funext (attach_new F S X d v)
      change probe K _ B (x (free F S X (e ∘ F.up (embed (S.add X) B)))) e ≠
        probe K _ B (y (free F S X (e ∘ F.up (embed (S.add X) B)))) e
      rw [k]
      exact t
  | _ =>
    refine ⟨d,?_,h⟩
    exact funext (fun i => congrArg d ((K two).id i))

theorem probe_map (K : Ty → Family) (f : Map S T) (A : Ty) (x : (table K A).Obj S)
    (e : Bits (K two) (finish T A)) :
    probe K T A ((table K A).up f x) e =
    (outputs K (endType A)).up (over f A) (probe K S A x (e ∘ (K two).up (over f A))) := by
  induction A generalizing S T with
  | arr A B _ ih =>
    let X := oneName A
    let F := K two
    let w := free F T X (e ∘ F.up (embed (T.add X) B))
    let u := free F S X ((e ∘ F.up (over (f.add X) B)) ∘ F.up (embed (S.add X) B))
    have h : w ∘ (F.fresh X).up f = u := by
      funext i
      change e (F.up (embed _ B) (F.up (f.add X) i.val)) =
        e (F.up (over (f.add X) B) (F.up (embed _ B) i.val))
      exact congrArg e ((F.seq (f.add X) (embed _ B) i.val).symm.trans
        ((congrArg (fun m => F.up m i.val) (over_seq (f.add X) B).symm).trans
          (F.seq (embed _ B) (over (f.add X) B) i.val)))
    change probe K _ B ((table K B).up (f.add X) (x (w ∘ (F.fresh X).up f))) e =
      (outputs K (endType B)).up (over (f.add X) B)
        (probe K _ B (x u) (e ∘ F.up (over (f.add X) B)))
    rw [h]
    exact ih (f.add X) (x u) e
  | _ => rfl

theorem probe_link (p : ∀ a, Link (K a) (J a)) (S : World) (A : Ty)
    (x : (table K A).Obj S) (e : Bits (J two) (finish S A)) :
    probe J S A ((tableMap p A).app S x) e =
      (outputMap p (endType A)).app (finish S A)
        (probe K S A x (e ∘ (p two).app (finish S A))) := by
  induction A generalizing S with
  | arr A B _ ih =>
    let X := oneName A
    let w := free (J two) S X (e ∘ (J two).up (embed (S.add X) B))
    let u := free (K two) S X
      ((e ∘ (p two).app (finish (S.add X) B)) ∘ (K two).up (embed (S.add X) B))
    have h : w ∘ ((p two).fresh X).app S = u := by
      funext i
      exact congrArg e ((p two).natural (embed (S.add X) B) i.val).symm
    change probe J _ B ((tableMap p B).app (S.add X) (x (w ∘ ((p two).fresh X).app S))) e =
      (outputMap p (endType B)).app (finish (S.add X) B)
        (probe K _ B (x u) (e ∘ (p two).app (finish (S.add X) B)))
    rw [h]
    exact ih (S.add X) (x u) e
  | _ => rfl

/-- Prescribe any final output at every extension of a fixed
    diagram. The nested table is forced, by separate. -/
theorem tabulate (K : Ty → Family) (S : World) (A : Ty) (d : Bits (K two) S)
    (g : ∀ e : Bits (K two) (finish S A), e ∘ (K two).up (embed S A) = d → Final K S A) :
    ∃ x : (table K A).Obj S, ∀ e h, probe K S A x e = g e h := by
  induction A generalizing S with
  | arr A B _ ih =>
    let X := oneName A
    let F := K two
    let R (v : Bits (F.fresh X) S) (t : (table K B).Obj (S.add X)) :=
      ∀ e : Bits F (finish (S.add X) B),
        e ∘ F.up (embed (S.add X) B) = attach F S X d v →
        ∀ h, probe K _ B t e = g e h
    have make (v : Bits (F.fresh X) S) : ∃ t, R v t := by
      have old_eq (e : Bits F (finish (S.add X) B))
          (r : e ∘ F.up (embed (S.add X) B) = attach F S X d v) :
          e ∘ F.up (embed S (.arr A B)) = d := by
        funext i
        change e (F.up ((old S X).seq (embed _ B)) i) = d i
        rw [F.seq]
        exact (congrFun r (F.up (old S X) i)).trans (attach_old F S X d v i)
      obtain ⟨t,h⟩ := ih (S.add X) (attach F S X d v) (fun e r => g e (old_eq e r))
      exact ⟨t,fun e r _ => h e r⟩
    obtain ⟨x,hx⟩ := Descent.gather (((F.fresh X).list S).arr Coordinates.bool)
      (Y := fun _ => (table K B).Obj (S.add X)) R make
    refine ⟨x,?_⟩
    intro e h
    let u := e ∘ F.up (embed (S.add X) B)
    have r : u ∘ F.up (old S X) = d := by
      funext i
      exact (congrArg e (F.seq (old S X) (embed _ B) i)).symm.trans (congrFun h i)
    have a := recover F S X u
    rw [r] at a
    exact hx (free F S X u) e a.symm h
  | _ =>
    have eq (e : Bits (K two) S) : e ∘ (K two).up (Map.id S) = e :=
      funext (fun i => congrArg e ((K two).id i))
    refine ⟨g d (eq d),?_⟩
    intro e h
    have p : e = d := (eq e).symm.trans h
    subst e
    rfl

theorem probe_ext (K : Ty → Family) (S : World) (A : Ty) (d : Bits (K two) S)
    (x y : (table K A).Obj S)
    (h : ∀ e : Bits (K two) (finish S A), e ∘ (K two).up (embed S A) = d →
      probe K S A x e = probe K S A y e) : x = y := by
  letI := ((table K A).list S).eq
  by_cases a : x = y
  · exact a
  · obtain ⟨e,b,c⟩ := separate K S A d x y a
    exact False.elim (c (h e b))

end P15.Diagrams
