import P15.Robust

/-! The label of a sum or product has one field for each side.
    Labels on functions take arguments at the original types. -/
namespace P15.Tracking
open Tm Guarded SyntaxRel
variable {Γ Δ : Cx} {A B : Ty} {p : Tm Γ two}

abbrev M := mark two
abbrev encTy (A : Ty) := A.inst M

def Fields : Ty → Ty
  | .prod A B | .sum A B => .prod (Fields A) (Fields B)
  | .arr A B => .arr A (Fields B)
  | _ => two

def decode (A : Ty) (y : Tm Γ (encTy A)) : Tm Γ A :=
  SyntaxRel.run (recover (yes (Γ := [])) A).dec .nil y

theorem decode_sub (A : Ty) (y : Tm Γ (encTy A)) (σ : Sub Γ Δ) :
    (decode A y).sub σ = decode A (y.sub σ) := by
  unfold decode
  rw [run_sub,Sub.nil_unique (Sub.nil.comp σ)]

theorem decode_match {x : Tm Γ A} {y : Tm Γ (encTy A)} (h : Match two A x y) :
    BetaEta x (decode A y) := EqAt.unconditional ((recover (yes (Γ := [])) A).recover .nil h)

def record : (A : Ty) → ∀ ⦃Γ⦄, Tm Γ A → Tm Γ (Fields A) → Tm Γ (encTy A)
  | .atom _, _, x, k => pair x k
  | .zero, _, x, _ => x
  | .one, _, x, _ => x
  | .prod A B, _, x, k => pair (record A x.fst k.fst) (record B x.snd k.snd)
  | .sum A B, _, x, k => split x
      (left (record A (var .vz) k.fst.wk)) (right (record B (var .vz) k.snd.wk))
  | .arr A B, _, f, k => lam (record B (app f.wk (decode A (var .vz)))
      (app k.wk (decode A (var .vz))))

theorem record_sub (x : Tm Γ A) (k : Tm Γ (Fields A)) (σ : Sub Γ Δ) :
    (record A x k).sub σ = record A (x.sub σ) (k.sub σ) := by
  induction A generalizing Γ Δ with
  | atom | zero | one => rfl
  | prod _ _ i j | sum _ _ i j =>
    simp only [record,sub,i,j,wk_sub,Sub.up] <;> rfl
  | arr A B _ j =>
    simp only [record,sub,j,wk_sub,decode_sub,Sub.up]
    erw [wk_sub k]

theorem Along.recording {x y : Tm Γ A} {k l : Tm Γ (Fields A)}
    (a : Along p x y) (b : Along p k l) : Along p (record A x k) (record A y l) := by
  have h := a.use (record A (var .vz) k.wk)
  have g := b.use (record A y.wk (var .vz))
  simp only [fill,record_sub,Tm.sub,wk_cons,sub_ids,Sub.cons] at h g
  exact h.trans g

theorem record_inl (x : Tm Γ A) (k : Tm Γ (Fields (.sum A B))) :
    BetaEta (record (.sum A B) (left x) k) (left (record A x k.fst)) := by
  rw [record]
  refine (Conv.leftβ _ _ _).trans ?_
  simp only [fill,sub,record_sub,Sub.cons,wk_cons]
  erw [sub_ids]
  exact .refl _

theorem record_inr (x : Tm Γ B) (k : Tm Γ (Fields (.sum A B))) :
    BetaEta (record (.sum A B) (right x) k) (right (record B x k.snd)) := by
  rw [record]
  refine (Conv.rightβ _ _ _).trans ?_
  simp only [fill,sub,record_sub,Sub.cons,wk_cons]
  erw [sub_ids]
  exact .refl _

theorem record_app (f : Tm Γ (.arr A B)) (k : Tm Γ (Fields (.arr A B)))
    (x : Tm Γ A) (y : Tm Γ (encTy A)) (h : Match two A x y) :
    BetaEta (app (record _ f k) y) (record B (app f x) (app k x)) := by
  rw [record]
  refine (Conv.appβ _ _).trans ?_
  simp only [fill,sub,record_sub,decode_sub,Sub.cons,wk_cons,sub_ids]
  erw [wk_cons,sub_ids]
  apply Along.finish
  have e := Along.of (p := yes) (decode_match h).symm
  exact ((Along.refl f).app e).recording ((Along.refl k).app e)

theorem record_match (x : Tm Γ A) (k : Tm Γ (Fields A)) : Match two A x (record A x k) := by
  induction A generalizing Γ with
  | atom =>
    apply Close.of
    intro Δ σ
    exact (Conv.fstβ _ _).symm
  | zero => exact Close.absurd x
  | one => exact Close.of (fun _ _ => True.intro)
  | prod A B i j =>
    exact (related_pair (i x.fst k.fst) (j x.snd k.snd)).change (.prodη rfl _) (.refl _)
  | arr A B _ j =>
    apply Close.of
    intro Δ σ
    rw [record_sub]
    intro Θ τ a b d
    erw [record_sub]
    exact (j _ _).change (.refl _) (record_app _ _ _ _ d)
  | sum A B i j =>
    let f := record (.sum A B) (var .vz) k.wk
    have act {Δ : Cx} (σ : Sub Γ Δ) (a : Tm Δ (.sum A B)) :
        SyntaxRel.run f σ a = record _ a (k.sub σ) := by
      simp only [SyntaxRel.run,f,record_sub,sub,Sub.cons,wk_cons]
    have proof : Match two (.sum A B) x (SyntaxRel.run f .ids x) := by
      refine sum_up f ?_ ?_ .ids x
      · intro Δ σ a
        rw [act]
        exact (related_left (i _ _)).change (.refl _) (record_inl _ _)
      · intro Δ σ a
        rw [act]
        exact (related_right (j _ _)).change (.refl _) (record_inr _ _)
    rw [act,sub_ids] at proof
    exact proof

end P15.Tracking
