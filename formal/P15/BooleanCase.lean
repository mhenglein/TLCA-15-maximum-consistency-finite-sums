import P15.Activity
import P15.Gates

/-! Boolean conclusions support unrestricted contexts, including
    arbitrary higher-order variables and arbitrary uses of 0. -/
namespace P15.Guarded
open Tm Support SyntaxRel
variable {Γ Δ : Cx} {A : Ty} {b : Tm Γ two}

theorem relatedEnv (c : Tm Δ two) (m : Model Δ single) (σ : Sub Γ Δ)
    (p : ∀ A ∈ Γ.flatMap parts, Handled c A) :
    ∃ τ : Sub (ctx (expand m) Γ) Δ, SyntaxRel.Together c (rel m) σ τ := by
  induction Γ with
  | nil => exact ⟨.nil,fun _ x => nomatch x⟩
  | cons A Γ ih =>
    obtain ⟨l⟩ := liveLift c m (σ .vz) (fun T e => p T (List.mem_append_left _ e))
    obtain ⟨τ,k⟩ := ih (fun _ y => σ (.vs y)) (fun T e => p T (List.mem_append_right _ e))
    refine ⟨Sub.cons (SyntaxRel.run l.enc .ids (σ .vz)) τ,?_⟩
    intro B x
    cases x with
    | vz => exact l.up .ids _
    | vs y => exact k y

theorem reflect_yes (b : Tm Γ two)
    (h : ∀ M, Allowed addPoint M → BetaEta (b.inst M) yes) : BetaEta b yes := by
  apply explore (Γ.flatMap parts)
  intro Δ σ p
  cases find Δ single (fun _ => trivial) (fun _ => ()) with
  | inl z => exact .zeroη rfl z _ _
  | inr m =>
    obtain ⟨τ,k⟩ := relatedEnv (b.sub σ) m σ p
    let a := liftType (c := b.sub σ) (rel m) Δ two
      (fun i d => False.elim (by simp [names] at d))
    have l := a.recover .ids (SyntaxRel.fundamental b k)
    have r := a.recover .ids (SyntaxRel.fundamental (yes (Γ := Γ)) k)
    have d := change_input a.dec (betaEta_sub (h _ (shape m)) τ) .ids
    exact close_guard (l.trans ((EqAt.of d).trans r.symm))

theorem bool_branch (i : Nat) (p : Kills b (.atom i)) (n : Kills b (neg (.atom i))) :
    BetaEta b yes := by
  apply reflect_yes
  intro M h
  have go (A : Ty) (k : Kills b A) (x : Tm (ctx M Γ) (A.inst M)) :
      BetaEta (b.inst M) yes := by
    have e := ambiguous true M k
    rw [inst_wk] at e
    have d := betaEta_sub e (.cons x .ids)
    rw [wk_cons,sub_ids] at d
    exact d
  rcases h i with a | a
  · apply go _ p
    rw [Ty.inst,a]
    exact left star
  · apply go _ n
    simp only [Ty.inst,a]
    exact lam (var .vz)

open Probes

theorem equal_test (s t : Tm Γ two) : BetaEta s t ↔ BetaEta (same s t) yes := by
  constructor
  · intro e
    have k : BetaEta (same (var .vz : Tm [two] two) (var .vz)) yes := by
      apply ground_complete (by simp [GroundCtx,two,Ty.ground]) (by exact ⟨trivial,trivial⟩)
      intro g
      simp only [same,iteTm,eval,eval_wk]
      cases g .vz <;> rfl
    have d := betaEta_sub k (.cons t .nil)
    simp only [same,ite_sub,sub,Sub.cons] at d
    exact (iteScrut _ _ e).trans d
  · intro e
    let x := (var .vz : Tm [two,two] two)
    let y := (var (.vs .vz) : Tm [two,two] two)
    have k : BetaEta (iteTm (same x y) x y) y := by
      apply ground_complete (by simp [GroundCtx,two,Ty.ground]) (by exact ⟨trivial,trivial⟩)
      intro g
      simp only [x,y,same,iteTm,eval,eval_wk]
      cases g .vz <;> cases g (.vs .vz) <;> rfl
    have d := betaEta_sub k (.cons s (.cons t .nil))
    simp only [x,y,same,ite_sub,sub,Sub.cons] at d
    exact (iteLeft star s t).symm.trans ((iteScrut s t e).symm.trans d)

theorem boolean_atomCase (s t : Tm Γ two) (i : Nat)
    (p : BetaEta (s.wk (B := .atom i)) t.wk)
    (n : BetaEta (s.wk (B := neg (.atom i))) t.wk) : BetaEta s t := by
  apply (equal_test s t).mpr
  apply bool_branch i
  · unfold Kills same
    simp only [ite_wk]
    exact (equal_test _ _).mp p
  · unfold Kills same
    simp only [ite_wk]
    exact (equal_test _ _).mp n

end P15.Guarded
