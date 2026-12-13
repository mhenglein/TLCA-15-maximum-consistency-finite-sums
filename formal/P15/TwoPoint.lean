import P15.Masks

namespace P15
open Tm

variable {Γ Δ : Cx} {A B : Ty} {U : List Nat}

theorem maskTheory : Theory (AtMasks U) where
  contains := fun _ _ _ _ h M _ => sound (ambiguous false M h)
  symm := fun _ _ _ _ h M m g => (h M m g).symm
  trans := fun _ _ _ _ _ h k M m g => (h M m g).trans (k M m g)
  plug := by
    intro Γ A Δ B c s t h M m
    rw [Hole.inst_plug, Hole.inst_plug]
    exact (c.inst M).preserve (h M m)
  wk := by
    intro Γ A B s t h M m g
    rw [Tm.inst_wk, Tm.inst_wk]
    let d : Valuation (ctx M Γ) := fun _ x => g (.vs x)
    exact (Tm.eval_ren _ _ d g (by intro _ x; rfl)).trans
      ((h M m d).trans (Tm.eval_ren _ _ d g (by intro _ x; rfl)).symm)

theorem Tested.reduce (γ : Tested U Γ)
    (step : ∀ Δ, BasisCtx U Δ → (Tm Δ .zero → False) →
      ∀ s t : Tm Δ A, AtMasks U s t → BetaEta s t)
    (s t : Tm Γ A) (h : AtMasks U s t) : BetaEta s t := by
  apply γ
  intro Δ d σ
  cases Support.find Δ bits bits_ground (fun _ => run yes) with
  | inl z => exact .zeroη rfl z _ _
  | inr r =>
    have z : Tm Δ .zero → False := fun t => Empty.elim ((t.inst r.M).eval r.env)
    exact step Δ d z _ _ (maskTheory.subst h σ)

def Detects (U : List Nat) (A : Ty) : Prop :=
  ∀ ⦃Γ⦄, Tested U Γ → ∀ s t : Tm Γ A, AtMasks U s t → BetaEta s t

theorem detectsAtom (i : Nat) : Detects U (.atom i) := by
  intro Γ γ
  apply γ.reduce
  intro Δ d z s t e
  obtain ⟨x,h⟩ := d.good z s
  obtain ⟨y,k⟩ := d.good z t
  have eq := d.distinguish z (maskTheory.trans (maskTheory.contains h.symm)
    (maskTheory.trans e (maskTheory.contains k)))
  subst y
  exact beta_subset true (h.trans k.symm)

theorem detectsZero : Detects U .zero := fun _ _ s t _ => .zeroη rfl s s t
theorem detectsOne : Detects U .one :=
  fun _ _ s t _ => (Conv.oneη rfl s).trans (Conv.oneη rfl t).symm

theorem Detects.prod (a : Detects U A) (b : Detects U B) : Detects U (.prod A B) := by
  intro Γ γ s t e
  have l : AtMasks U (fst s) (fst t) := fun M m g => congrArg Prod.fst (e M m g)
  have r : AtMasks U (snd s) (snd t) := fun M m g => congrArg Prod.snd (e M m g)
  exact (Conv.prodη rfl s).trans ((pairCongr (a γ _ _ l) (b γ _ _ r)).trans
    (Conv.prodη rfl t).symm)

theorem Detects.sum (a : Detects U A) (b : Detects U B) : Detects U (.sum A B) := by
  intro Γ γ
  apply γ.reduce
  intro Δ d z s t e
  obtain ⟨M,m,⟨g⟩⟩ := d.satisfy z
  rcases d.good z s with ⟨x,h,_⟩ | ⟨x,h,_⟩ <;>
    rcases d.good z t with ⟨y,k,_⟩ | ⟨y,k,_⟩
  all_goals
    have p := maskTheory.trans (maskTheory.contains h.symm) (maskTheory.trans e (maskTheory.contains k))
    refine (beta_subset true h).trans (Conv.trans ?_ (beta_subset true k).symm)
  · have eq : AtMasks U x y := fun N n v => Sum.inl.inj (p N n v)
    exact Conv.plug (.left .here : Hole Δ A Δ (.sum A B)) (a d.tested x y eq)
  · cases p M m g
  · cases p M m g
  · have eq : AtMasks U x y := fun N n v => Sum.inr.inj (p N n v)
    exact Conv.plug (.right .here : Hole Δ B Δ (.sum A B)) (b d.tested x y eq)

theorem Detects.arr (a : DataInput U A) (b : Detects U B) : Detects U (.arr A B) := by
  intro Γ γ s t h
  have k := maskTheory.applyBoth (maskTheory.wk (B := A) h) (maskTheory.refl (var .vz))
  exact (Conv.arrη rfl s).trans ((lamCongr (b (a γ) _ _ k)).trans (Conv.arrη rfl t).symm)

theorem Negative.unique (a : Negative A) (s t : Tm Γ A) : BetaEta s t := by
  induction A generalizing Γ with
  | zero => exact .zeroη rfl s s t
  | arr X Y _ ih =>
    exact (Conv.arrη rfl s).trans ((lamCongr (ih a _ _)).trans (Conv.arrη rfl t).symm)
  | atom | prod | sum | one => cases a

/-- U covers the atoms under input refutations. No restrictions on
    intermediate syntax or on the domains of the refutations. -/
def InputIn (U : List Nat) : Ty → Prop
  | .atom _ | .one | .zero => True
  | .sum A B | .prod A B => InputIn U A ∧ InputIn U B
  | .arr A B => A.ground ∧ InputIn U B ∨ Negative B ∧ Covered U (.arr A B)

def OutputIn (U : List Nat) : Ty → Prop
  | .atom _ | .one | .zero => True
  | .sum A B | .prod A B => OutputIn U A ∧ OutputIn U B
  | .arr A B => InputIn U A ∧ OutputIn U B ∨ Negative B

theorem input_ok (a : InputIn U A) : DataInput U A := by
  induction A with
  | atom i => exact dataAtom i
  | zero => exact dataZero
  | one => exact dataOne
  | sum _ _ l r => exact .sum (l a.1) (r a.2)
  | prod _ _ l r => exact .prod (l a.1) (r a.2)
  | arr _ _ _ r =>
    rcases a with ⟨g,b⟩ | n
    · exact dataArrow (ground_small g) (r b)
    · exact fun _ t => t.basic (.inr n)

theorem output_ok (a : OutputIn U A) : Detects U A := by
  induction A with
  | atom i => exact detectsAtom i
  | zero => exact detectsZero
  | one => exact detectsOne
  | sum _ _ l r => exact .sum (l a.1) (r a.2)
  | prod _ _ l r => exact .prod (l a.1) (r a.2)
  | arr X Y _ r =>
    rcases a with ⟨i,o⟩ | n
    · exact .arr (input_ok i) (r o)
    · exact fun _ _ s t _ => Negative.unique (A := .arr X Y) n s t

def InputsIn (U : List Nat) (Γ : Cx) : Prop := ∀ A ∈ Γ, InputIn U A

theorem inputs_ok (h : InputsIn U Γ) : Tested U Γ := by
  induction Γ with
  | nil => exact BasisCtx.nil.tested
  | cons A Γ ih =>
    exact input_ok (h _ List.mem_cons_self) (ih (fun _ e => h _ (List.mem_cons_of_mem _ e)))

theorem supports_complete (γ : InputsIn U Γ) (a : OutputIn U A) {s t : Tm Γ A} :
    AtMasks U s t ↔ BetaEta s t :=
  ⟨output_ok a (inputs_ok γ) s t, fun h M _ => sound (ambiguous true M h)⟩

theorem candidate_supports {R : Rel} (h : Candidate R) (γ : InputsIn U Γ) (a : OutputIn U A)
    {s t : Tm Γ A} (e : R s t) : BetaEta s t :=
  (supports_complete γ a).mp (fun _ m => candidate_finite h e _ (maskGround m))

abbrev Input := InputIn []
abbrev Output := OutputIn []
abbrev Inputs := InputsIn []
def AtBits : Rel := fun {_ _} s t => Agree emptyAtoms (s.inst bits) (t.inst bits)

theorem two_point_complete (γ : Inputs Γ) (a : Output A) {s t : Tm Γ A} :
    AtBits s t ↔ BetaEta s t := by
  rw [← supports_complete γ a]
  simp [AtMasks, masks, AtBits]

theorem candidate_open {R : Rel} (h : Candidate R) (γ : Inputs Γ) (a : Output A)
    {s t : Tm Γ A} (e : R s t) : BetaEta s t := candidate_supports h γ a e

end P15
