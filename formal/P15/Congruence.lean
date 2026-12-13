import P15.Maximum

namespace P15
open Tm
variable {Γ Δ Ξ : Cx} {A B C X Y : Ty} {R : Rel}

def Sub.nil : Sub [] Γ := fun _ x => nomatch x

theorem Sub.nil_unique (σ : Sub [] Γ) : σ = .nil := by
  funext _ x; cases x

theorem Theory.refl (r : Theory R) (s : Tm Γ A) : R s s := r.contains (.refl _)

theorem Theory.applyBoth (r : Theory R) {s t : Tm Γ (.arr A B)} {a b : Tm Γ A}
    (p : R s t) (q : R a b) : R (.app s a) (.app t b) :=
  r.trans (r.plug (.appL .here a) p) (r.plug (.appR t .here) q)

theorem Theory.closed (r : Theory R) {s t : Tm [] A} (p : R s t) (Γ : Cx) :
    R (s.sub (Sub.nil (Γ := Γ))) (t.sub .nil) := by
  induction Γ with
  | nil =>
    rw [← Sub.nil_unique (Sub.ids (Γ := [])), sub_ids, sub_ids]
    exact p
  | cons B Γ ih =>
    have e := r.wk (B := B) ih
    simp only [Tm.wk, Tm.sub_ren] at e
    rw [Sub.nil_unique ((Sub.nil (Γ := Γ)).thenRen (fun _ x => Var.vs (B := B) x))] at e
    exact e

theorem Sub.eta (σ : Sub (A :: Γ) Δ) :
    Sub.cons (σ .vz) (fun _ x => σ (.vs x)) = σ := by
  funext _ x; cases x <;> rfl

/-- Even simultaneous replacement by related open arguments follows from
    the operations in Theory. Abstract and apply the newest argument last. -/
theorem Theory.replace (r : Theory R) {s t : Tm Γ A} (h : R s t) (σ τ : Sub Γ Δ)
    (rel : ∀ ⦃B⦄ (x : Var Γ B), R (σ x) (τ x)) : R (s.sub σ) (t.sub τ) := by
  induction Γ generalizing A with
  | nil =>
    rw [Sub.nil_unique σ, Sub.nil_unique τ]
    exact r.closed h _
  | cons B Γ ih =>
    let f : Sub Γ Δ := fun _ x => σ (.vs x)
    let g : Sub Γ Δ := fun _ x => τ (.vs x)
    have p := ih (r.plug (.lam .here) h) f g (fun _ x => rel (.vs x))
    have e := r.applyBoth p (rel .vz)
    have l := Conv.appβ (e := false) (s.sub (f.up B)) (σ .vz)
    have k := Conv.appβ (e := false) (t.sub (g.up B)) (τ .vz)
    rw [fill_up, Sub.eta] at l k
    exact r.trans (r.symm (r.contains l)) (r.trans e (r.contains k))

theorem Theory.subst (r : Theory R) {s t : Tm Γ A} (h : R s t) (σ : Sub Γ Δ) :
    R (s.sub σ) (t.sub σ) := r.replace h σ σ (fun _ _ => r.refl _)

theorem betaEta_sub {s t : Tm Γ A} (h : BetaEta s t) (σ : Sub Γ Δ) :
    BetaEta (s.sub σ) (t.sub σ) := (theory true).subst h σ

theorem change_input (s : Tm (A :: Γ) B) {x y : Tm Δ A} (p : BetaEta x y) (σ : Sub Γ Δ) :
    BetaEta (s.sub (.cons x σ)) (s.sub (.cons y σ)) := by
  apply (theory true).replace (.refl _) _ _
  intro C v
  cases v with
  | vz => exact p
  | vs => exact .refl _

theorem splitCongr {s : Tm Γ (.sum A B)} {l l' : Tm (A :: Γ) C} {r r' : Tm (B :: Γ) C}
    (a : BetaEta l l') (b : BetaEta r r') :
    BetaEta (.split s l r) (.split s l' r') :=
  (Conv.plug (.branchL s .here r) a).trans (Conv.plug (.branchR s l' .here) b)

theorem lamCongr {s t : Tm (A :: Γ) B} (a : BetaEta s t) : BetaEta s.lam t.lam :=
  Conv.plug (.lam .here) a

theorem pairCongr {s t : Tm Γ A} {u v : Tm Γ B} (a : BetaEta s t) (b : BetaEta u v) :
    BetaEta (.pair s u) (.pair t v) :=
  (Conv.plug (.pairL .here u) a).trans (Conv.plug (.pairR t .here) b)

end P15
