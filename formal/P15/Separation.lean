import P15.Maximum
import P15.Presentation

namespace P15
open Tm

def GroundCtx (Γ : Cx) : Prop := ∀ A ∈ Γ, Ty.ground A
def GroundMap (M : Assignment) : Prop := ∀ i, (M i).ground

variable {Γ Δ : Cx} {A B : Ty} {M : Assignment}

theorem GroundMap.ty (m : GroundMap M) (A : Ty) : (A.inst M).ground := by
  induction A with
  | zero | one => trivial
  | atom i => exact m i
  | sum A B a b | prod A B a b | arr A B a b => exact ⟨a,b⟩

theorem GroundMap.cx (m : GroundMap M) (Γ : Cx) : GroundCtx (ctx M Γ) := by
  intro A h
  obtain ⟨B, _, rfl⟩ := List.mem_map.mp h
  exact m.ty B

def close : (Δ : Cx) → GroundCtx Δ → (g : Valuation Δ) → (c : Hole Γ A Δ B) →
    { d : Hole Γ A [] B // ∀ t, (d.plug t).eval (Env.nil (V := emptyAtoms)) = (c.plug t).eval g }
  | [], _, g, c => ⟨c, by
      have e : g = .nil := by funext _ x; cases x
      rw [e]; exact fun _ => rfl⟩
  | X :: Δ, h, g, c =>
    let a := (present X (h X List.mem_cons_self)).write (Γ := Δ) (g .vz)
    let tail : Valuation Δ := fun _ x => g (.vs x)
    let d := close Δ (fun _ e => h _ (List.mem_cons_of_mem _ e)) tail (.appL (.lam c) a.val)
    ⟨d.val, by
      intro t
      refine (d.property t).trans ?_
      have e : Env.push tail (g .vz) = g := by funext _ x; cases x <;> rfl
      simp only [Hole.plug, eval, a.property tail, e]⟩

abbrev run (t : Tm [] A) : D A := t.eval .nil

theorem run_yes {p : Tm [] two} (h : run p = run yes) : Beta p yes := by
  rcases boolCanonical p with a | a
  · exact a
  · have bad : Sum.inl (β := Unit) () = Sum.inr () :=
      h.symm.trans (sound (V := emptyAtoms) a .nil)
    cases bad

theorem run_no {p : Tm [] two} (h : run p = run no) : Beta p no := by
  rcases boolCanonical p with a | a
  · have bad : Sum.inr (α := Unit) () = Sum.inl () :=
      h.symm.trans (sound (V := emptyAtoms) a .nil)
    cases bad
  · exact a

/-- A single closed function distinguishes closed inputs with different
    ground values. Only the input type has to be ground. -/
def discriminate (a : A.ground) (s t : Tm [] A) (ne : run s ≠ run t) :
    { f : Tm [] (.arr A two) // Beta (.app f s) yes ∧ Beta (.app f t) no } := by
  let p := present A a
  letI := p.values.eq
  let k : D A → Tm [A] two := fun x => if run s = x then yes else no
  let test := p.read (var .vz : Tm [A] A) k
  let f : Tm [] (.arr A two) := lam test.val
  have result (w : Tm [] A) : run (app f w) =
      (k (run w)).eval (Env.push .nil (run w)) := test.property _
  refine ⟨f,run_yes ?_,run_no ?_⟩
  · rw [result,show k (run s) = yes from if_pos rfl]
    rfl
  · rw [result,show k (run t) = no from if_neg ne]
    rfl

/-- The returned context is syntax, including all arguments closing Γ.
    Its two computations need beta only. -/
def separate (h : GroundCtx Γ) (a : A.ground) (s t : Tm Γ A)
    (g : Valuation Γ) (ne : s.eval g ≠ t.eval g) :
    { c : Hole Γ A [] two // Beta (c.plug s) yes ∧ Beta (c.plug t) no } := by
  let d := close Γ h g (Hole.here (Γ := Γ) (A := A))
  have value (u : Tm Γ A) : run (d.val.plug u) = u.eval g := d.property u
  let f := discriminate a (d.val.plug s) (d.val.plug t) (by rwa [value,value])
  exact ⟨.appR f.val d.val,f.property⟩

/-- Scherer's closed-type finite models (Definitions 3, 5-9). -/
def FiniteEq : Rel := fun {_ _} s t =>
  ∀ M : Assignment, GroundMap M → Agree emptyAtoms (s.inst M) (t.inst M)

theorem contextual_finite : Included Contextual FiniteEq := by
  intro Γ A s t eq M h g
  letI := (present _ (h.ty A)).values.eq
  by_cases same : (s.inst M).eval g = (t.inst M).eval g
  · exact same
  · obtain ⟨c,l,r⟩ := separate (h.cx Γ) (h.ty A) (s.inst M) (t.inst M) g same
    exact False.elim (different false (l.symm.trans ((eq M h c).trans r)))

theorem finite_contextual : Included FiniteEq Contextual := by
  intro Γ A s t eq M h c
  have e := c.preserve (eq M h) .nil
  rcases boolCanonical (c.plug (s.inst M)) with l | l
  · exact l.trans (run_yes (e.symm.trans (sound l .nil))).symm
  · exact l.trans (run_no (e.symm.trans (sound l .nil))).symm

theorem eta_finite : Included BetaEta FiniteEq := by
  intro Γ A s t e M _
  exact sound (ambiguous true M e)

theorem candidate_finite {R : Rel} (h : Candidate R) : Included R FiniteEq :=
  fun _ _ _ _ e => contextual_finite (candidate_contextual h e)

/-- No quantification over competitors or contexts in this obligation. -/
def FiniteCompleteness : Prop := Included FiniteEq BetaEta

theorem reflection_iff_finite : Reflection ↔ FiniteCompleteness :=
  ⟨fun r _ _ _ _ h => r (finite_contextual h), fun r _ _ _ _ h => r (contextual_finite h)⟩

end P15
