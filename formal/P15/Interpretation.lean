import P15.Parameters
import P15.Conversion

/-! Interpretation of open judgements as arrows. We multiply on the
    right by the type of each newly bound variable. -/
namespace P15.BCCC
variable (C : BCCC) (V : Nat → C.Obj)

def obj (C : BCCC) (V : Nat → C.Obj) : Ty → C.Obj
  | .atom i => V i
  | .zero => C.zero
  | .one => C.one
  | .prod A B => C.prod (C.obj V A) (C.obj V B)
  | .sum A B => C.sum (C.obj V A) (C.obj V B)
  | .arr A B => C.arr (C.obj V A) (C.obj V B)

def context (C : BCCC) (V : Nat → C.Obj) : Cx → C.Obj
  | [] => C.one
  | A :: Γ => C.prod (C.context V Γ) (C.obj V A)

def proj (C : BCCC) (V : Nat → C.Obj) {Γ : Cx} {A : Ty} : Var Γ A → C.Hom (C.context V Γ) (C.obj V A)
  | .vz => C.snd
  | .vs x => C.seq C.fst (C.proj V x)

def den (C : BCCC) (V : Nat → C.Obj) {Γ : Cx} {A : Ty} : Tm Γ A → C.Hom (C.context V Γ) (C.obj V A)
  | .var x => C.proj V x
  | .star => C.terminal
  | .abort t => C.seq (C.den V t) C.initial
  | .pair s t => C.pair (C.den V s) (C.den V t)
  | .fst t => C.seq (C.den V t) C.fst
  | .snd t => C.seq (C.den V t) C.snd
  | .left t => C.seq (C.den V t) C.inl
  | .right t => C.seq (C.den V t) C.inr
  | .split t l r => C.splitAt (C.den V t) (C.den V l) (C.den V r)
  | .lam t => C.curry (C.den V t)
  | .app f t => C.applyTo (C.den V f) (C.den V t)

variable {Γ Δ : Cx} {A B : Ty}

def RenSquare (ρ : Ren Γ Δ) (h : C.Hom (C.context V Δ) (C.context V Γ)) : Prop :=
  ∀ ⦃T⦄ (x : Var Γ T), C.proj V (ρ x) = C.seq h (C.proj V x)

theorem ren_up {ρ : Ren Γ Δ} {h : C.Hom (C.context V Δ) (C.context V Γ)}
    (g : C.RenSquare V ρ h) (B : Ty) :
    C.RenSquare V (ρ.up B) (C.lift h (C.obj V B)) := by
  intro T x
  cases x with
  | vz => exact (C.pair_snd _ _).symm
  | vs x =>
    erw [Ren.up,proj,g,proj,← C.assoc,← C.assoc,lift,C.pair_fst]
    rfl

theorem den_ren (t : Tm Γ A) (ρ : Ren Γ Δ) (h : C.Hom (C.context V Δ) (C.context V Γ))
    (g : C.RenSquare V ρ h) : C.den V (t.ren ρ) = C.seq h (C.den V t) := by
  induction t generalizing Δ <;> simp only [Tm.ren,den]
  case var x => exact g x
  case star => exact C.terminal_ext _ _
  case abort i | fst i | snd i | left i | right i => erw [i _ _ g,C.assoc]
  case pair i j => erw [i _ _ g,j _ _ g,C.seq_pair]
  case split i j k =>
    erw [i _ _ g,j _ _ (C.ren_up V g _),k _ _ (C.ren_up V g _),C.seq_split]
    rfl
  case lam i =>
    erw [i _ _ (C.ren_up V g _),C.seq_curry]
    rfl
  case app i j =>
    erw [i _ _ g,j _ _ g,C.seq_apply]
    rfl

theorem den_wk (t : Tm Γ A) :
    C.den V (t.wk (B := B)) = C.seq C.fst (C.den V t) :=
  C.den_ren V t (fun _ x => .vs x) C.fst (fun _ _ => rfl)

theorem den_under (t : Tm (A :: Γ) B) (D : Ty) :
    C.den V (t.under D) = C.seq (C.lift C.fst (C.obj V A)) (C.den V t) :=
  C.den_ren V t _ _ (C.ren_up V (ρ := fun _ x => .vs x) (h := C.fst) (fun _ _ => rfl) A)

def SubSquare (σ : Sub Γ Δ) (h : C.Hom (C.context V Δ) (C.context V Γ)) : Prop :=
  ∀ ⦃T⦄ (x : Var Γ T), C.den V (σ x) = C.seq h (C.proj V x)

theorem sub_up {σ : Sub Γ Δ} {h : C.Hom (C.context V Δ) (C.context V Γ)}
    (g : C.SubSquare V σ h) (B : Ty) :
    C.SubSquare V (σ.up B) (C.lift h (C.obj V B)) := by
  intro T x
  cases x with
  | vz => exact (C.pair_snd _ _).symm
  | vs x =>
    erw [Sub.up,C.den_wk,g,proj,← C.assoc,← C.assoc,lift,C.pair_fst]
    rfl

theorem den_sub (t : Tm Γ A) (σ : Sub Γ Δ) (h : C.Hom (C.context V Δ) (C.context V Γ))
    (g : C.SubSquare V σ h) : C.den V (t.sub σ) = C.seq h (C.den V t) := by
  induction t generalizing Δ <;> simp only [Tm.sub,den]
  case var x => exact g x
  case star => exact C.terminal_ext _ _
  case abort i | fst i | snd i | left i | right i => erw [i _ _ g,C.assoc]
  case pair i j => erw [i _ _ g,j _ _ g,C.seq_pair]
  case split i j k =>
    erw [i _ _ g,j _ _ (C.sub_up V g _),k _ _ (C.sub_up V g _),C.seq_split]
    rfl
  case lam i =>
    erw [i _ _ (C.sub_up V g _),C.seq_curry]
    rfl
  case app i j =>
    erw [i _ _ g,j _ _ g,C.seq_apply]
    rfl

theorem den_fill (t : Tm (A :: Γ) B) (u : Tm Γ A) :
    C.den V (t.fill u) = C.seq (C.pair C.id (C.den V u)) (C.den V t) := by
  apply C.den_sub V t (Sub.cons u .ids)
  intro T x
  cases x with
  | vz => exact (C.pair_snd _ _).symm
  | vs x =>
    erw [proj,← C.assoc,C.pair_fst,C.id_seq]
    rfl

end P15.BCCC
