import P15.Algorithm
import P15.Gates

/-!
Constructive completeness for tables of pairs of constant-function probes.
Every observer is a fresh variable. Its argument domain can be an arbitrary
type, with shared atoms. Arbitrary background assumptions may rule out leaves.
-/
namespace P15.Probes
open Tm
variable {Γ Δ : Cx} {A P : Ty}

abbrev units : Assignment := fun _ => .one
theorem unitsGround : GroundMap units := fun _ => trivial

/-- P collects the domain witnesses required by the path above this node. -/
def Under (P : Ty) (s t : Tm Γ two) : Prop :=
  ∀ ⦃Δ⦄ (σ : Sub Γ Δ), Tm Δ P → BetaEta (s.sub σ) (t.sub σ)

structure Failure (P : Ty) (s t : Tm Γ two) where
  M : Assignment
  small : Support.Allowed units M
  ground : GroundMap M
  need : D (P.inst M)
  env : Valuation (ctx M Γ)
  ne : (s.inst M).eval env ≠ (t.inst M).eval env

abbrev Solve (s t : Tm Γ two) :=
  ∀ P, Search (Under P s t) (Failure P s t)

def solveLeaf (Γ : Cx) (i j : Bool) : Solve (leaf (Γ := Γ) i) (leaf j) := fun P =>
  if e : i = j then .all (by subst j; exact fun _ _ _ => .refl _)
  else
    match Support.find (P :: Γ) units unitsGround (fun _ => ()) with
    | .inl z => .all (fun _ σ p => .zeroη rfl (z.sub (.cons p σ)) _ _)
    | .inr r => .found ⟨r.M,r.allowed,r.ground,r.env .vz,fun _ x => r.env (.vs x),by
        intro eq
        cases i <;> cases j <;> first | exact e rfl | cases eq⟩

abbrev Branches (Γ : Cx) := Bool → Bool → Tm Γ two
def node (A : Ty) (s : Branches Γ) : Tm (Observer A :: Γ) two :=
  let f : Tm (Observer A :: Γ) (Observer A) := var .vz
  quad (oneTest f) (otherTest f) (s true true).wk (s true false).wk
    (s false true).wk (s false false).wk

theorem node_sub (s : Branches Γ) (f : Tm Δ (Observer A)) (σ : Sub Γ Δ) :
    (node A s).sub (.cons f σ) = quad (oneTest f) (otherTest f)
      ((s true true).sub σ) ((s true false).sub σ)
      ((s false true).sub σ) ((s false false).sub σ) := by
  simp only [node, quad, ite_sub, wk_cons]
  rfl

theorem nodeUnder {s t : Branches Γ}
    (l : Under P (s true true) (t true true))
    (u : Under (.prod P A) (s true false) (t true false))
    (w : Under (.prod P A) (s false true) (t false true))
    (r : Under P (s false false) (t false false)) :
    Under P (node A s) (node A t) := by
  intro Δ σ p
  let f := σ .vz
  let τ : Sub Γ Δ := fun _ x => σ (.vs x)
  have e : Sub.cons f τ = σ := Sub.eta σ
  rw [← e, node_sub, node_sub]
  have lift {x y : Tm Γ two} (d : Under (.prod P A) x y) :
      BetaEta ((x.sub τ).wk (B := A)) (y.sub τ).wk := by
    let ρ := Sub.comp τ (Sub.shift (Γ := Δ) (A := A))
    have h := d ρ (pair p.wk (var .vz))
    unfold ρ at h
    rw [← sub_sub, ← sub_sub, shift_eq, shift_eq] at h
    exact h
  refine (mixed f _ _ (lift u) (lift w)).trans ?_
  have iteCong {a b c d : Tm Δ two} (q : Tm Δ two)
      (h : BetaEta a c) (k : BetaEta b d) :
      BetaEta (iteTm q a b) (iteTm q c d) :=
    splitCongr (.wk h) (.wk k)
  exact iteCong _ (iteCong _ (l τ p) (.refl _)) (iteCong _ (.refl _) (r τ p))

def tag (b : Bool) : D two := if b then run yes else run no

theorem node_eval (M : Assignment) (s : Branches Γ) (g : Valuation (ctx M Γ))
    (f : (D (A.inst M) → D two) → D two) (i j : Bool)
    (l : f (fun _ => run yes) = tag i) (r : f (fun _ => run no) = tag j) :
    ((node A s).inst M).eval (g.push (A := (Observer A).inst M) f) =
      ((s i j).inst M).eval g := by
  simp only [node,oneTest,otherTest,quad,iteTm,inst_wk,inst,Var.inst,eval,eval_wk,Env.push]
  let c (x y : Bool) : D two :=
    ((s x y).inst M).wk.eval (g.push (A := (Observer A).inst M) f)
  change Sum.elim (fun _ => Sum.elim (fun _ => c true true) (fun _ => c true false)
      (f (fun _ => run no)))
    (fun _ => Sum.elim (fun _ => c false true) (fun _ => c false false)
      (f (fun _ => run no))) (f (fun _ => run yes)) = _
  have step (x y : Bool) : c x y = ((s x y).inst M).eval g :=
    eval_wk (B := (Observer A).inst M) _ g f
  rw [l,r]
  cases i <;> cases j <;> exact step _ _

def ascend {s t : Branches Γ} (A P : Ty) {Q : Ty} {i j : Bool}
    (k : Failure Q (s i j) (t i j)) (p : D (P.inst k.M))
    (f : (D (A.inst k.M) → D two) → D two)
    (l : f (fun _ => run yes) = tag i) (r : f (fun _ => run no) = tag j) :
    Failure P (node A s) (node A t) :=
  ⟨k.M,k.small,k.ground,p,k.env.push (A := (Observer A).inst k.M) f,by
    rw [node_eval k.M s k.env f i j l r, node_eval k.M t k.env f i j l r]
    exact k.ne⟩

def solveNode {s t : Branches Γ} (A : Ty) (h : ∀ i j, Solve (s i j) (t i j)) :
    Solve (node A s) (node A t) := fun P =>
  match h true true P with
  | .found k => .found (ascend A P k k.need (fun _ => run yes) rfl rfl)
  | .all l =>
    match h false false P with
    | .found k => .found (ascend A P k k.need (fun _ => run no) rfl rfl)
    | .all r =>
      match h true false (.prod P A) with
      | .found k => .found (ascend A P k k.need.1 (fun b => b k.need.2) rfl rfl)
      | .all u =>
        match h false true (.prod P A) with
        | .found k => .found (ascend A P k k.need.1
            (fun b => Sum.elim (fun _ => run no) (fun _ => run yes) (b k.need.2)) rfl rfl)
        | .all w => .all (nodeUnder l u w r)

structure SmallSeparator (s t : Tm Γ two) where
  M : Assignment
  small : Support.Allowed units M
  ground : GroundMap M
  witness : Separator M s t

def Solve.compare {s t : Tm Γ two} (d : Solve s t) :
    Search (BetaEta s t) (SmallSeparator s t) :=
  match d .one with
  | .all eq => .all (by simpa only [sub_ids] using eq .ids star)
  | .found w =>
    let c := separate (w.ground.cx Γ) (w.ground.ty two) _ _ w.env w.ne
    .found ⟨w.M,w.small,w.ground,⟨c.val,c.property.1,c.property.2⟩⟩

def Table : List Ty → Type
  | [] => Bool
  | _ :: As => Bool → Bool → Table As

def programAt (Γ : Cx) : (As : List Ty) → Table As → Tm (As.map Observer ++ Γ) two
  | [], b => leaf b
  | A :: As, s => node A (fun i j => programAt Γ As (s i j))

def solver (Γ : Cx) : (As : List Ty) → (s t : Table As) →
    Solve (programAt Γ As s) (programAt Γ As t)
  | [], s, t => solveLeaf Γ s t
  | A :: As, s, t =>
    solveNode (s := fun i j => programAt Γ As (s i j)) (t := fun i j => programAt Γ As (t i j))
      A (fun i j => solver Γ As (s i j) (t i j))

def compareTables (Γ : Cx) (As : List Ty) (s t : Table As) :
    Search (BetaEta (programAt Γ As s) (programAt Γ As t))
      (SmallSeparator (programAt Γ As s) (programAt Γ As t)) :=
  (solver Γ As s t).compare

theorem table_maximum {R : Rel} (h : Candidate R) (Γ : Cx) (As : List Ty) (s t : Table As)
    (e : R (programAt Γ As s) (programAt Γ As t)) :
    BetaEta (programAt Γ As s) (programAt Γ As t) := by
  cases compareTables Γ As s t with
  | all p => exact p
  | found c => exact False.elim (h.consistent (c.witness.collapse h.toTheory h.types e))

open Examples
abbrev background := [Ty.arr X (.arr Y .zero), Ty.one]

theorem example_as_table (r : Table4) :
    programAt background [X,Y] r = program r := by
  unfold program observed tree
  simp only [programAt,node,quad,ite_wk]
  have k {Δ : Cx} {T : Ty} (b : Bool) : (leaf (Γ := Δ) b).wk (B := T) =
      leaf b := by cases b <;> rfl
  simp only [k]
  rfl

end P15.Probes
