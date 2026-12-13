import P15.BooleanReflection
import P15.Pair

/-! At fixed support the remaining question is whether every
    infeasible finite path of Boolean calls is provably false. -/
namespace P15.Tracking
open Tm SyntaxRel LongForms Probes Guarded
variable {Γ : Cx} {p q s t : Tm Γ two}

inductive Path : Tm Γ two → Prop where
  | start : Path yes
  | left {q p : Tm Γ two} : Head q → Path p → Path (iteTm q p no)
  | right {q p : Tm Γ two} : Head q → Path p → Path (iteTm q no p)

def PathReflection : Prop :=
  ∀ ⦃Γ⦄ ⦃p : Tm Γ two⦄, (∀ ⦃A⦄, Var Γ A → Simple A) →
    Tm Γ Z → Path p → FiniteEq p no → BetaEta p no

def Forces (p s : Tm Γ two) : Prop :=
  ∀ M, GroundMap M → ∀ g : Valuation (ctx M Γ),
    (p.inst M).eval g = Sum.inl () → (s.inst M).eval g = Sum.inl ()

theorem Forces.left (h : Forces p (iteTm q s t)) : Forces (iteTm q p no) s := by
  intro M m g e
  rw [eval_if] at e
  cases v : (q.inst M).eval g with
  | inl a =>
    rw [v] at e
    have d := h M m g e
    rw [eval_if,v] at d
    exact d
  | inr a => rw [v] at e; cases e

theorem Forces.right (h : Forces p (iteTm q s t)) : Forces (iteTm q no p) t := by
  intro M m g e
  rw [eval_if] at e
  cases v : (q.inst M).eval g with
  | inl a => rw [v] at e; cases e
  | inr a =>
    rw [v] at e
    have d := h M m g e
    rw [eval_if,v] at d
    exact d

theorem Forces.blocked (h : Forces p no) : FiniteEq p no := by
  intro M m g
  cases v : (p.inst M).eval g with
  | inl u => cases h M m g v
  | inr u => rfl

theorem path_tree (r : PathReflection) : TreeReflection := by
  intro Γ b c z h e
  suffices ∀ {v : Bool} {Δ A} {t : Tm Δ A}, Form v t → v = false →
      ∀ a : A = two, (∀ ⦃B⦄, Var Δ B → Simple B) → Tm Δ Z →
      ∀ p, Path p → Forces p (a ▸ t) → Along p (a ▸ t) yes from
    (this h rfl rfl c z yes .start (fun M m g _ => e M m g)).finish
  intro v Δ A t d
  induction d with
  | head | arg => intro h; contradiction
  | point | abs => intro _ g; contradiction
  | yes => intro; intros; exact .refl _
  | no =>
    intro _ _ j x p a f
    have k := r j x a (Forces.blocked f)
    exact Along.guard (p := no) (.mk (iteRight _ _ _)) k
  | test _ u _ _ _ l w =>
    intro _ g j x p a f
    subst g
    exact Along.join (l rfl rfl j x _ (.left u a) f.left) (w rfl rfl j x _ (.right u a) f.right)

theorem fixed_iff_paths : Transfer.FixedReflection ↔ PathReflection := by
  constructor
  · intro h Γ p _ _ _ e
    exact (equal_test _ _).mpr (fixed_boolean h (finite_same e))
  · intro h
    exact fixed_iff_tree.mpr (path_tree h)

theorem maximum_iff_paths : Maximum BetaEta ↔ OtherAtom ∧ PathReflection := by
  rw [Transfer.maximum_iff_fixed,atomCase_iff_other,fixed_iff_paths]

end P15.Tracking
