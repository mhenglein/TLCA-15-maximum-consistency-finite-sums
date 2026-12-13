import P15.ProbeSearch

/-! Allow two arbitrary arguments to a fresh observer. The same two
    arguments must be used by both programs. Their four branches are
    arbitrary Boolean terms in the background context. -/
namespace P15.Probes
open Tm
variable {Γ : Cx} {B : Ty} {U : List Nat}

def askPair (x y : Tm Γ B) (s : Branches Γ) : Tm (.arr B two :: Γ) two :=
  let f : Tm (.arr B two :: Γ) (.arr B two) := var .vz
  quad (app f x.wk) (app f y.wk) (s true true).wk (s true false).wk
    (s false true).wk (s false false).wk

def gate (s t : Branches Γ) : Tm Γ two :=
  checkBoth (s true false) (t true false) (s false true) (t false true)

/-- The observer disappears from all three equations. -/
def Conditions (R : Rel) (x y : Tm Γ B) (s t : Branches Γ) : Prop :=
  R (s true true) (t true true) ∧ R (s false false) (t false false) ∧
    R (iteTm (gate s t) x y) x

theorem pair_join {x y : Tm Γ B} {s t : Branches Γ} (h : Conditions BetaEta x y s t) :
    BetaEta (askPair x y s) (askPair x y t) := by
  obtain ⟨l,r,k⟩ := h
  let f : Tm (.arr B two :: Γ) (.arr B two) := var .vz
  let a := app f x.wk
  let b := app f y.wk
  have w := Conv.wk (B := .arr B two) k
  rw [ite_wk] at w
  have e : BetaEta (iteTm (gate s t).wk a b) a :=
    (moveCaseArg _ f x.wk y.wk).trans ((theory true).applyBoth (.refl f) w)
  unfold gate checkBoth same at e
  simp only [ite_wk] at e
  have both (q : Tm (.arr B two :: Γ) two) {u v w z : Tm (.arr B two :: Γ) two}
      (d : BetaEta u v) (c : BetaEta w z) : BetaEta (iteTm q u w) (iteTm q v z) :=
    splitCongr (.wk d) (.wk c)
  have m := gated_pair a b (s true true).wk (s true false).wk (t true false).wk
    (s false true).wk (t false true).wk (s false false).wk
  exact (iteScrut _ _ e).symm.trans (m.trans ((iteScrut _ _ e).trans
    (both a (both b (.wk l) (.refl _)) (both b (.refl _) (.wk r)))))

theorem ask_eval (M : Assignment) (x y : Tm Γ B) (s : Branches Γ)
    (g : Valuation (ctx M Γ)) (f : D (B.inst M) → D two) (i j : Bool)
    (l : f ((x.inst M).eval g) = tag i) (r : f ((y.inst M).eval g) = tag j) :
    ((askPair x y s).inst M).eval (g.push (A := (Ty.arr B two).inst M) f) =
      ((s i j).inst M).eval g := by
  simp only [askPair,quad,iteTm,inst_wk,inst,Var.inst,eval,eval_wk,Env.push]
  let v : Valuation (ctx M (.arr B two :: Γ)) := g.push (A := (Ty.arr B two).inst M) f
  let c (a b : Bool) : D two := ((s a b).inst M).wk.eval v
  change Sum.elim
    (fun _ => Sum.elim (fun _ => c true true) (fun _ => c true false)
      (f ((y.inst M).wk.eval v)))
    (fun _ => Sum.elim (fun _ => c false true) (fun _ => c false false)
      (f ((y.inst M).wk.eval v))) (f ((x.inst M).wk.eval v)) = _
  have step {T : Ty} (a : Tm Γ T) : (a.inst M).wk.eval v = (a.inst M).eval g :=
    eval_wk (B := (Ty.arr B two).inst M) _ g f
  rw [step x,step y,l,r]
  cases i <;> cases j <;> exact step _

theorem eval_if (M : Assignment) (g : Valuation (ctx M Γ)) (p : Tm Γ two) (x y : Tm Γ B) :
    ((iteTm p x y).inst M).eval g =
      Sum.elim (fun _ => (x.inst M).eval g) (fun _ => (y.inst M).eval g)
        ((p.inst M).eval g) := by
  simp only [iteTm,inst,inst_wk,eval,eval_wk]
  rfl

theorem pair_reduce {M : Assignment} (m : GroundMap M) {x y : Tm Γ B} {s t : Branches Γ}
    (h : Agree emptyAtoms ((askPair x y s).inst M) ((askPair x y t).inst M)) :
    Conditions (fun {_ _} a b => Agree emptyAtoms (a.inst M) (b.inst M)) x y s t := by
  have pick (g : Valuation (ctx M Γ)) (f : D (B.inst M) → D two) (i j : Bool)
      (l : f ((x.inst M).eval g) = tag i) (r : f ((y.inst M).eval g) = tag j) :
      ((s i j).inst M).eval g = ((t i j).inst M).eval g :=
    (ask_eval M x y s g f i j l r).symm.trans
      ((h (g.push (A := (Ty.arr B two).inst M) f)).trans (ask_eval M x y t g f i j l r))
  refine ⟨fun g => pick g (fun _ => run yes) true true rfl rfl,
    fun g => pick g (fun _ => run no) false false rfl rfl, ?_⟩
  intro g
  letI := (present (B.inst M) (m.ty B)).values.eq
  rw [eval_if]
  by_cases e : (x.inst M).eval g = (y.inst M).eval g
  · cases ((gate s t).inst M).eval g
    · rfl
    · exact e.symm
  have mix (i j : Bool) : ((s i j).inst M).eval g = ((t i j).inst M).eval g :=
    pick g (fun a => if a = (y.inst M).eval g then tag j else tag i) i j
      (if_neg e) (if_pos rfl)
  have pass : ((gate s t).inst M).eval g = run yes := by
    unfold gate checkBoth same
    simp only [eval_if]
    rw [mix true false, mix false true]
    cases ((t true false).inst M).eval g <;> cases ((t false true).inst M).eval g <;> rfl
  rw [pass]
  rfl

theorem pair_masks {x y : Tm Γ B} {s t : Branches Γ}
    (h : AtMasks U (askPair x y s) (askPair x y t)) : Conditions (AtMasks U) x y s t :=
  ⟨fun M m => (pair_reduce (maskGround m) (h M m)).1,
   fun M m => (pair_reduce (maskGround m) (h M m)).2.1,
   fun M m => (pair_reduce (maskGround m) (h M m)).2.2⟩

theorem pair_finite {x y : Tm Γ B} {s t : Branches Γ}
    (h : FiniteEq (askPair x y s) (askPair x y t)) : Conditions FiniteEq x y s t :=
  ⟨fun M m => (pair_reduce m (h M m)).1,
   fun M m => (pair_reduce m (h M m)).2.1,
   fun M m => (pair_reduce m (h M m)).2.2⟩

/-- No restrictions on the argument type or background are needed
    to eliminate the observer when comparing finite interpretations. -/
theorem pair_finite_iff {x y : Tm Γ B} {s t : Branches Γ} :
    FiniteEq (askPair x y s) (askPair x y t) ↔ Conditions FiniteEq x y s t := by
  refine ⟨pair_finite, ?_⟩
  rintro ⟨l,r,k⟩
  apply finite_iff_instances.mpr
  intro M m
  let lift (b : Branches Γ) : Branches (ctx M Γ) := fun i j => (b i j).inst M
  have samePair (b : Branches Γ) :
      (askPair x y b).inst M = askPair (x.inst M) (y.inst M) (lift b) := by
    simp only [askPair,quad,iteTm,inst,inst_wk,Var.inst,lift]
    rfl
  rw [samePair,samePair]
  refine pair_join ⟨finite_iff_instances.mp l M m, finite_iff_instances.mp r M m, ?_⟩
  have e := finite_iff_instances.mp k M m
  have eq : (iteTm (gate s t) x y).inst M =
      iteTm (gate (lift s) (lift t)) (x.inst M) (y.inst M) := by
    simp only [gate,checkBoth,same,iteTm,inst,inst_wk,lift]
    rfl
  rw [eq] at e
  exact e

theorem pair_conditions (γ : InputsIn U Γ) (b : OutputIn U B) {x y : Tm Γ B} {s t : Branches Γ} :
    AtMasks U (askPair x y s) (askPair x y t) ↔ Conditions BetaEta x y s t := by
  constructor
  · intro h
    obtain ⟨l,r,e⟩ := pair_masks h
    have d : OutputIn U two := ⟨trivial,trivial⟩
    exact ⟨(supports_complete γ d).mp l,(supports_complete γ d).mp r,(supports_complete γ b).mp e⟩
  · exact fun h M m => eta_finite (pair_join h) M (maskGround m)

theorem pair_complete (γ : InputsIn U Γ) (b : OutputIn U B) {x y : Tm Γ B} {s t : Branches Γ} :
    AtMasks U (askPair x y s) (askPair x y t) ↔ BetaEta (askPair x y s) (askPair x y t) :=
  ⟨fun h => pair_join ((pair_conditions γ b).mp h),
   fun h M m => eta_finite h M (maskGround m)⟩

theorem pair_maximum {R : Rel} (h : Candidate R) (γ : InputsIn U Γ) (b : OutputIn U B)
    {x y : Tm Γ B} {s t : Branches Γ} (e : R (askPair x y s) (askPair x y t)) :
    BetaEta (askPair x y s) (askPair x y t) :=
  (pair_complete γ b).mp (fun M m => candidate_finite h e M (maskGround m))

def comparePair (γ : InputsIn U Γ) (b : OutputIn U B) (x y : Tm Γ B) (s t : Branches Γ) :
    Search (BetaEta (askPair x y s) (askPair x y t))
      (SupportedSeparator U (askPair x y s) (askPair x y t)) :=
  match tryMasks U (askPair x y s) (askPair x y t) (masks U) (fun _ h => h) with
  | .all h => .all ((pair_complete γ b).mp h)
  | .found w => .found w

end P15.Probes
