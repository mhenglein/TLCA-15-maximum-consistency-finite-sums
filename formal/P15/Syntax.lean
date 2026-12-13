/-! Intrinsically typed syntax. Contexts list the newest binder first. -/
namespace P15

inductive Ty where
  | atom (i : Nat)
  | zero
  | one
  | prod (A B : Ty)
  | sum (A B : Ty)
  | arr (A B : Ty)
  deriving DecidableEq, Repr

abbrev Cx := List Ty
abbrev two := Ty.sum .one .one

inductive Var : Cx → Ty → Type where
  | vz : Var (A :: Γ) A
  | vs : Var Γ A → Var (B :: Γ) A

inductive Tm : Cx → Ty → Type where
  | var : Var Γ A → Tm Γ A
  | star : Tm Γ .one
  | abort : Tm Γ .zero → Tm Γ A
  | pair : Tm Γ A → Tm Γ B → Tm Γ (.prod A B)
  | fst : Tm Γ (.prod A B) → Tm Γ A
  | snd : Tm Γ (.prod A B) → Tm Γ B
  | left : Tm Γ A → Tm Γ (.sum A B)
  | right : Tm Γ B → Tm Γ (.sum A B)
  | split : Tm Γ (.sum A B) → Tm (A :: Γ) C → Tm (B :: Γ) C → Tm Γ C
  | lam : Tm (A :: Γ) B → Tm Γ (.arr A B)
  | app : Tm Γ (.arr A B) → Tm Γ A → Tm Γ B

variable {Γ Δ Ξ : Cx} {A B C : Ty}

def yes : Tm Γ two := .left .star
def no : Tm Γ two := .right .star

abbrev Ren (Γ Δ : Cx) := ∀ ⦃A⦄, Var Γ A → Var Δ A
abbrev Sub (Γ Δ : Cx) := ∀ ⦃A⦄, Var Γ A → Tm Δ A

def Ren.up (ρ : Ren Γ Δ) (B : Ty) : Ren (B :: Γ) (B :: Δ)
  | _, .vz => .vz
  | _, .vs x => .vs (ρ x)

def Tm.ren {Γ Δ : Cx} {A : Ty} (ρ : Ren Γ Δ) : Tm Γ A → Tm Δ A
  | .var x => .var (ρ x)
  | .star => .star
  | .abort t => .abort (t.ren ρ)
  | .pair s t => .pair (s.ren ρ) (t.ren ρ)
  | .fst t => .fst (t.ren ρ)
  | .snd t => .snd (t.ren ρ)
  | .left t => .left (t.ren ρ)
  | .right t => .right (t.ren ρ)
  | .split t l r => .split (t.ren ρ) (l.ren (ρ.up _)) (r.ren (ρ.up _))
  | .lam t => .lam (t.ren (ρ.up _))
  | .app f t => .app (f.ren ρ) (t.ren ρ)

def Tm.wk (t : Tm Γ A) : Tm (B :: Γ) A := t.ren (fun _ x => .vs x)
def Sub.up (σ : Sub Γ Δ) (B : Ty) : Sub (B :: Γ) (B :: Δ)
  | _, .vz => .var .vz
  | _, .vs x => (σ x).wk

def Tm.sub {Γ Δ : Cx} {A : Ty} (σ : Sub Γ Δ) : Tm Γ A → Tm Δ A
  | .var x => σ x
  | .star => .star
  | .abort t => .abort (t.sub σ)
  | .pair s t => .pair (s.sub σ) (t.sub σ)
  | .fst t => .fst (t.sub σ)
  | .snd t => .snd (t.sub σ)
  | .left t => .left (t.sub σ)
  | .right t => .right (t.sub σ)
  | .split t l r => .split (t.sub σ) (l.sub (σ.up _)) (r.sub (σ.up _))
  | .lam t => .lam (t.sub (σ.up _))
  | .app f t => .app (f.sub σ) (t.sub σ)

def Sub.ids : Sub Γ Γ := fun _ x => .var x
def Sub.cons (u : Tm Δ B) (σ : Sub Γ Δ) : Sub (B :: Γ) Δ
  | _, .vz => u
  | _, .vs x => σ x

def Tm.fill (t : Tm (B :: Γ) A) (u : Tm Γ B) : Tm Γ A := t.sub (Sub.cons u .ids)

abbrev Assignment := Nat → Ty
def Ty.ground : Ty → Prop
  | .atom _ => False
  | .one | .zero => True
  | .prod A B | .sum A B | .arr A B => A.ground ∧ B.ground

def Ty.inst (M : Assignment) : Ty → Ty
  | .atom i => M i
  | .one => .one
  | .zero => .zero
  | .prod A B => .prod (A.inst M) (B.inst M)
  | .sum A B => .sum (A.inst M) (B.inst M)
  | .arr A B => .arr (A.inst M) (B.inst M)

abbrev ctx (M : Assignment) (Γ : Cx) := Γ.map (Ty.inst M)

def Var.inst {Γ : Cx} {A : Ty} (M : Assignment) : Var Γ A → Var (ctx M Γ) (A.inst M)
  | .vz => .vz
  | .vs x => .vs (x.inst M)

def Tm.inst {Γ : Cx} {A : Ty} (M : Assignment) : Tm Γ A → Tm (ctx M Γ) (A.inst M)
  | .var x => .var (x.inst M)
  | .star => .star
  | .abort t => .abort (t.inst M)
  | .pair s t => .pair (s.inst M) (t.inst M)
  | .fst t => .fst (t.inst M)
  | .snd t => .snd (t.inst M)
  | .left t => .left (t.inst M)
  | .right t => .right (t.inst M)
  | .split t l r => .split (t.inst M) (l.inst M) (r.inst M)
  | .lam t => .lam (t.inst M)
  | .app f t => .app (f.inst M) (t.inst M)

end P15
