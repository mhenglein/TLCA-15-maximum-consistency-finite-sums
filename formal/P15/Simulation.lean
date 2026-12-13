import P15.SemanticModel

/-! Adequacy of the finite model for all ranked forms up to a
    fixed size. For an argument one rank lower use its raised witness
    at the current rank. Raising preserves the induction measure. -/
namespace P15.Diagrams
open Transfer SyntaxRel LongForms Tm
variable {Γ : Cx} {U : World} {A B : Ty} {n s : Nat} {M : Assignment} {b : Bool}
variable {d : Diagram (n+1) U} {c : Code (n+1) U M} {e : Values U M}

def Ranked.cost {Γ : Cx} {A : Ty} {t : Tm Γ A} {b : Bool} {n : Nat}
    (i : Ranked n b t) : Nat :=
  match i with
  | .head _ _ | .yes | .no => 1
  | .point a | .abs _ a => a.cost + 1
  | .arg a r => a.cost + r.cost + 1
  | .test _ a r k => a.cost + r.cost + k.cost + 1

theorem Ranked.raise_cost {t : Tm Γ A} (i : Ranked n b t) : i.raise.cost = i.cost := by
  induction i <;> simp_all only [raise,cost]

theorem Ranked.pos {t : Tm Γ A} (i : Ranked n b t) : 0 < i.cost := by
  cases i <;> simp [cost]

def actual (e : Values U M) : {Γ : Cx} → Map (namesOf Γ) U → Valuation (ctx M Γ)
  | [], _ => .nil
  | A :: Γ, f => (actual e (Γ := Γ) ((old _ (oneName A)).seq f)).push (e (lastName f))

theorem actual_var (e : Values U M) (f : Map (namesOf Γ) U) (x : Var Γ A) :
    actual e f (x.inst M) = e ((assignNames Γ).map f x) := by
  induction x with
  | vz => rfl
  | vs x i => exact i ((old _ _).seq f)

def Tracks (s : Nat) (d : Diagram (n+1) U) (c : Code (n+1) U M) (e : Values U M)
    {Γ : Cx} (f : Map (namesOf Γ) U) {A : Ty} {t : Tm Γ A} :
    {b : Bool} → Ranked (n+1) b t → Prop
  | true, i => Takes s d c e A (i.read ((assignNames Γ).map f) d)
    ((t.inst M).eval (actual e f))
  | false, i => Matches d c e A f
    (i.read (assignNames Γ) (d ∘ (keys (n+1) two).up f)) ((t.inst M).eval (actual e f))

theorem Tracks.input {f : Map (namesOf Γ) U} {t : Tm Γ A} {i : Ranked n false t}
    (h : Tracks s d c e f i.raise) (p : Γ.length ≤ s) :
    Describes s d c e A ((t.inst M).eval (actual e f))
      (i.read ((assignNames Γ).map f) (cut d)) := by
  let a := d ∘ (keys (n+1) two).up f
  let t₀ := i.read (assignNames Γ) (cut a)
  refine ⟨Γ,context_mem f p,f,t₀,?_,?_⟩
  · have g := i.read_raise (assignNames Γ) a
    rw [Higher] at g
    unfold t₀
    rw [g]
    exact h
  · unfold t₀ a
    rw [cut_map]
    exact i.read_map f _ _

theorem Tracks.boolean {f : Map (namesOf Γ) U} {t : Tm Γ two} {i : Ranked (n+1) true t}
    (h : Tracks s d c e f i) :
    let r := d ∘ (keys (n+1) two).up f
    (t.inst M).eval (actual e f) = bitVal M (r (i.read (assignNames Γ) r two ())) := by
  dsimp only [Function.comp_apply]
  rw [i.read_map f _ d two ()]
  exact h

theorem Tracks.abstract {f : Map (namesOf Γ) U} {t : Tm (A :: Γ) B}
    {i : Ranked (n+1) false t} (a : Simple A)
    (h : ∀ g : Map (namesOf (A :: Γ)) U, Tracks s d c e g i) :
    Tracks s d c e f (.abs a i) := by
  intro g u
  have k : attach (keys (n+1) two) (namesOf Γ) (oneName A)
      (d ∘ (keys (n+1) two).up f) (extra d g) = d ∘ (keys (n+1) two).up g := by
    rw [← u]
    have l : d ∘ (keys (n+1) two).up ((old _ (oneName A)).seq g) =
        (d ∘ (keys (n+1) two).up g) ∘ (keys (n+1) two).up (old (namesOf Γ) (oneName A)) :=
      funext (fun x => congrArg d (Family.seq _ _ _ x))
    rw [l]
    exact recover _ _ _ _
  change Matches d c e B g
    (i.read ((assignNames Γ).push A) (attach _ _ _ (d ∘ (keys (n+1) two).up f) (extra d g)))
    ((t.inst M).eval ((actual e f).push (e (lastName g))))
  rw [k,← u]
  exact h g

theorem simulation (w : ∀ {A} (x : Typed U A), ServesAt s d c e A x)
    (r : Nat) {t : Tm Γ A} (i : Ranked (n+1) b t)
    (p : i.cost ≤ r) (q : Γ.length + r ≤ s) (f : Map (namesOf Γ) U) : Tracks s d c e f i := by
  induction r generalizing Γ A b with
  | zero => exact False.elim (Nat.not_le_of_lt i.pos p)
  | succ r ih =>
    cases i with
    | head x a =>
      rw [Tracks,Tm.inst,Tm.eval,actual_var]
      exact w _
    | arg i j =>
      rw [Ranked.cost] at p
      have l := ih i (by omega) (by omega) f
      have g := ih j.raise (by rw [Ranked.raise_cost]; omega) (by omega) f
      exact l _ _ (g.input (by omega))
    | point i =>
      rw [Ranked.cost] at p
      have a := ih i (by omega) (by omega) f
      rw [Tracks, Ranked.read]
      erw [Matches]
      erw [i.read_map f _ d Z ()]
      exact a
    | yes | no => rfl
    | test a i j k =>
      rw [Ranked.cost] at p
      have b := ih i (by omega) (by omega) f
      have l := ih j (by omega) (by omega) f
      have g := ih k (by omega) (by omega) f
      rw [Tracks,Ranked.read,Probes.eval_if,b.boolean]
      split
      · rename_i h
        rw [h]
        exact l
      · rename_i h
        rw [Bool.eq_false_iff.mpr h]
        exact g
    | abs a i =>
      rw [Ranked.cost] at p
      exact Tracks.abstract a (fun g => ih i (by omega) (by simp only [List.length_cons]; omega) g)

end P15.Diagrams
