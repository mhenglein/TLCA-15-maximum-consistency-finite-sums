import P15.TwoPoint

namespace P15
open Tm

def valuations : (Γ : Cx) → GroundCtx Γ → List (Valuation Γ)
  | [], _ => [.nil]
  | A :: Γ, γ =>
    let rest := valuations Γ (fun B e => γ B (List.mem_cons_of_mem _ e))
    (present A (γ A List.mem_cons_self)).values.elems.flatMap
      (fun v => rest.map (fun g => Env.push g v))

theorem valuations_cover {Γ : Cx} (γ : GroundCtx Γ) (g : Valuation Γ) :
    g ∈ valuations Γ γ := by
  induction Γ with
  | nil =>
    have e : g = .nil := by funext _ v; cases v
    exact List.mem_singleton.mpr e
  | cons A Γ ih =>
    let t : Valuation Γ := fun _ x => g (.vs x)
    have e : Env.push t (g .vz) = g := by funext _ x; cases x <;> rfl
    rw [valuations]
    exact List.mem_flatMap.mpr ⟨g .vz, (present A _).values.covers _,
      List.mem_map.mpr ⟨t, ih _ _, e⟩⟩

inductive Search (P : Prop) (W : Type) : Type where
  | all (proof : P)
  | found (witness : W)

def scan {α : Type} (p : α → Prop) [DecidablePred p] :
    (xs : List α) → Search (∀ x ∈ xs, p x) {x // ¬ p x}
  | [] => .all (by intro _ h; cases h)
  | x :: xs =>
    if h : p x then
      match scan p xs with
      | .all q => .all (List.forall_mem_cons.mpr ⟨h,q⟩)
      | .found w => .found w
    else .found ⟨x,h⟩

variable {Γ : Cx} {A : Ty} {M : Assignment}

structure Separator (M : Assignment) (s t : Tm Γ A) where
  hole : Hole (ctx M Γ) (A.inst M) [] two
  l : Beta (hole.plug (s.inst M)) yes
  r : Beta (hole.plug (t.inst M)) no

theorem Separator.refute {s t : Tm Γ A} (w : Separator M s t) (m : GroundMap M) :
    ¬ BetaEta s t := by
  intro e
  have b := candidate_contextual (candidate true) e M m w.hole
  exact different false (w.l.symm.trans (b.trans w.r))

theorem Separator.collapse {R : Rel} (h : Theory R) (a : Ambiguous R)
    {s t : Tm Γ A} (w : Separator M s t) (p : R s t) : Total R :=
  h.collapse dropBinder (h.trans (h.contains w.l.symm)
    (h.trans (h.plug w.hole (a M p)) (h.contains w.r)))

/-- Decide one instantiation without a classical oracle. -/
def atModel (m : GroundMap M) (s t : Tm Γ A) :
    Search (Agree emptyAtoms (s.inst M) (t.inst M)) (Separator M s t) :=
  letI := (present _ (m.ty A)).values.eq
  match scan (fun g : Valuation (ctx M Γ) => (s.inst M).eval g = (t.inst M).eval g)
        (valuations _ (m.cx Γ)) with
  | .all h => .all (fun g => h g (valuations_cover _ g))
  | .found ⟨g, ne⟩ =>
    let d := separate (m.cx Γ) (m.ty A) (s.inst M) (t.inst M) g ne
    .found ⟨d.val, d.property.1, d.property.2⟩

structure SupportedSeparator (U : List Nat) (s t : Tm Γ A) where
  model : Assignment
  tested : model ∈ masks U
  proof : Separator model s t

def tryMasks (U : List Nat) (s t : Tm Γ A) :
    (ms : List Assignment) → (∀ M ∈ ms, M ∈ masks U) →
    Search (∀ M ∈ ms, Agree emptyAtoms (s.inst M) (t.inst M)) (SupportedSeparator U s t)
  | [], _ => .all (by intro _ h; cases h)
  | M :: ms, ok =>
    match atModel (maskGround (ok M List.mem_cons_self)) s t with
    | .found w => .found ⟨M,ok M List.mem_cons_self,w⟩
    | .all e =>
      match tryMasks U s t ms (fun N n => ok N (List.mem_cons_of_mem _ n)) with
      | .found w => .found w
      | .all k => .all (List.forall_mem_cons.mpr ⟨e,k⟩)

def compareSupports {U : List Nat} (γ : InputsIn U Γ) (a : OutputIn U A) (s t : Tm Γ A) :
    Search (BetaEta s t) (SupportedSeparator U s t) :=
  match tryMasks U s t (masks U) (fun _ h => h) with
  | .all e => .all ((supports_complete γ a).mp e)
  | .found w => .found w

def separateSupports {U : List Nat} (γ : InputsIn U Γ) (a : OutputIn U A)
    (s t : Tm Γ A) (ne : ¬ BetaEta s t) : SupportedSeparator U s t :=
  match compareSupports γ a s t with
  | .all h => False.elim (ne h)
  | .found w => w

/-- With no optional atoms, the separator has a fixed model. -/
def compareOpen (γ : Inputs Γ) (a : Output A) (s t : Tm Γ A) :
    Search (BetaEta s t) (Separator bits s t) :=
  match atModel bits_ground s t with
  | .all e => .all ((two_point_complete γ a).mp e)
  | .found w => .found w

def constructiveSeparation (γ : Inputs Γ) (a : Output A) (s t : Tm Γ A)
    (ne : ¬ BetaEta s t) : Separator bits s t :=
  match compareOpen γ a s t with
  | .all h => False.elim (ne h)
  | .found w => w

def openDecision (γ : Inputs Γ) (a : Output A) (s t : Tm Γ A) : Decidable (BetaEta s t) :=
  match compareOpen γ a s t with
  | .all h => .isTrue h
  | .found w => .isFalse (w.refute bits_ground)

/-- A precise constructive strengthening of the outstanding implication. -/
def PositiveSeparation : Prop :=
  ∀ ⦃Γ A⦄ ⦃s t : Tm Γ A⦄, ¬ BetaEta s t →
    ∃ M, GroundMap M ∧ Nonempty (Separator M s t)

theorem separate_of_reflection (r : Reflection) : PositiveSeparation := by
  intro Γ A s t ne
  apply Classical.byContradiction
  intro missing
  apply ne
  apply reflection_iff_finite.mp r
  intro M m
  cases atModel m s t with
  | all h => exact h
  | found w => exact False.elim (missing ⟨M,m,⟨w⟩⟩)

end P15
