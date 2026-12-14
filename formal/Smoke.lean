import P15
import Lean

open P15 P15.Examples P15.Boundary

def testOpen (γ : Inputs Γ) (a : Output A) (s t : Tm Γ A) : Bool :=
  match compareOpen γ a s t with
  | .all _ => true
  | .found _ => false

def testModel (m : GroundMap M) (s t : Tm Γ A) : Bool :=
  match atModel m s t with
  | .all _ => true
  | .found _ => false

theorem varsOK : Inputs vars := by simp [Inputs, InputsIn, vars, X, InputIn]
theorem boolOK : Output two := by exact ⟨trivial,trivial⟩
theorem noneOK : Inputs [] := by simp [Inputs, InputsIn]

#guard !testOpen varsOK (by trivial) first second
#guard testOpen varsOK (by trivial) first first
#guard !testOpen noneOK boolOK yes no
#guard testOpen noneOK boolOK (.app (.lam (.var .vz)) yes) yes
#guard testModel bits_ground thrice once
#guard !testModel triple_ground thrice once
#guard testModel (M := allZero) (fun _ => trivial) (yes (Γ := Γ₀)) no
#guard !testModel (M := allOne) (fun _ => trivial) (yes (Γ := Γ₀)) no
#guard !testModel (M := allZero) (fun _ => trivial) (yes (Γ := Γ₁)) no
#guard testModel (M := allOne) (fun _ => trivial) (yes (Γ := Γ₁)) no

theorem nnOK : InputsIn [0] Γ₀ := by
  simp [InputsIn, InputIn, Γ₀, NN, neg, Negative, Covered, Support.names, X]
theorem negOK : InputsIn [0] Γ₁ := by
  simp [InputsIn, InputIn, Γ₁, neg, Negative, Covered, Support.names, X]

def probe (γ : InputsIn [0] Γ) (s t : Tm Γ two) : Option Ty :=
  match compareSupports γ (by exact ⟨trivial,trivial⟩) s t with
  | .all _ => none
  | .found w => some (w.model 0)

#guard probe nnOK yes no == some two
#guard probe negOK yes no == some .zero
#guard probe negOK yes yes == none

theorem mixedOK : InputsIn [0,1] [NN,neg Y] := by
  simp [InputsIn,InputIn,NN,neg,Negative,Covered,Support.names,X,Y]

def mixedChoice : Option (Ty × Ty) :=
  match compareSupports mixedOK (A := two) (by exact ⟨trivial,trivial⟩) yes no with
  | .all _ => none
  | .found w => some (w.model 0,w.model 1)

#guard mixedChoice == some (two,.zero)

def tableCheck (Γ : Cx) (s t : Probes.Table4) : Bool :=
  match Probes.compareTables Γ [X,Y] s t with
  | .all _ => true
  | .found _ => false

#guard tableCheck Probes.background Probes.special Probes.blank
#guard !tableCheck [.one] Probes.special Probes.blank
#guard !tableCheck Probes.background (fun _ _ _ _ => true) Probes.blank
#guard tableCheck [.zero] (fun _ _ _ _ => true) Probes.blank

open Probes

def exceptional : Row [X,Y] := .cons true false (.cons true false .nil)
def possible (Γ : Cx) {As : List Ty} (r : Row As) : Bool :=
  match Support.find (r.need .one :: Γ) units unitsGround (fun _ => ()) with
  | .inl _ => false
  | .inr _ => true

#guard exceptional.read special != exceptional.read blank
#guard exceptional.need .one == .prod (.prod .one X) Y
#guard !possible background exceptional
#guard possible [.one] exceptional
#guard possible background (.cons true false (.cons true true .nil) : Row [X,Y])
#guard !possible [] (.cons false true .nil : Row [.zero])
#guard possible [] (.cons false false .nil : Row [.zero])
#guard possible [] (.cons false true (.cons true false .nil) : Row [X,X])

example : ¬ Reachable background exceptional := by
  intro h
  have k := (table_iff_reachable background [X,Y] special blank).mp
    (by rw [example_as_table, example_as_table]; exact same_program) exceptional h
  exact differentLeaves k

example : Reachable [.one] exceptional := by
  apply (reachable_iff _ _).mpr
  intro z
  let g : Valuation (ctx units [exceptional.need .one, .one]) :=
    Env.push (Env.push (A := .one) .nil ()) (A := (exceptional.need .one).inst units)
      (((),()),())
  exact Empty.elim ((z.inst units).eval g)

#check reachable_iff
#check table_iff_rows
#check table_iff_reachable

#check Probes.table_maximum
#check Probes.compareTables
#check Probes.example_as_table
#check supports_complete
#check separateSupports
#check maximum
#check maximum_iff_joint
#check finite_maximum
#check maximum_iff_maximal
#check two_point_complete
#check constructiveSeparation
#check Support.repair
#check Probes.same_program
#check Focused.exists_selector
#check Focused.named_distinct
#check Focused.local_failure
#check Boundary.distinct
#check Examples.lostInNeutralModel

open Transfer

def signsXY : Marks := fun i => i == 0
theorem signsOK : Marked signsXY [X, neg Y] two := by
  intro i e
  simp [Support.names,X,Y,neg] at e
  rcases e with rfl | rfl
  · exact ⟨.var .vz⟩
  · exact ⟨.var (.vs .vz)⟩

example (s t : Tm [X,neg Y] two) : FixedTests signsXY s t ↔ FiniteEq s t :=
  fixed_iff signsOK

def mixedSize : Assignment := fun i => if i == 0 then two else if i == 1 then .zero else three
theorem mixedGround : GroundMap mixedSize := by
  intro i
  unfold mixedSize
  split
  · exact bits_ground 0
  · split
    · trivial
    · exact triple_ground 0

def larger := expand mixedSize mixedGround [0,1,2]
#guard larger 0 == larger 2
#guard larger 1 == .zero
#guard !testModel (expandGround mixedGround [0,1,2]) thrice once

#check maximum_iff_split
#check maximum_iff_fixed
#check uniform_maximum
#check fixed_iff

def mixedAlone (A : Ty) : Bool :=
  match compareTables [] [A] (fun i j => i && !j) (fun _ _ => false) with
  | .all _ => true
  | .found _ => false

#guard mixedAlone .zero
#guard !mixedAlone .one

-- A nonconstant pair of probes to the same fresh observer.
abbrev baseCtx := [two, X]
abbrev queryType := Ty.arr X X
theorem baseOK : Inputs baseCtx := by simp [Inputs,InputsIn,baseCtx,two,X,InputIn]
theorem queryOK : Output queryType := .inl ⟨trivial,trivial⟩

example : ¬ Inputs (.arr queryType two :: baseCtx) := by
  intro h
  rcases h _ List.mem_cons_self with a | b
  · exact a.1.1
  · exact b.1

def bit : Tm baseCtx two := .var .vz
def identityQuery : Tm baseCtx queryType := .lam (.var .vz)
def constantQuery : Tm baseCtx queryType := .lam (.var (.vs (.vs .vz)))
def conditionalQuery := iteTm bit identityQuery constantQuery
def mixedOutput (v : Tm baseCtx two) : Branches baseCtx :=
  fun i j => if i && !j then v else no

def checkPair (x y : Tm baseCtx queryType) (v : Tm baseCtx two) : Bool :=
  match comparePair baseOK queryOK x y (mixedOutput v) (fun _ _ => no) with
  | .all _ => true
  | .found _ => false

#guard checkPair identityQuery conditionalQuery bit
#guard !checkPair identityQuery conditionalQuery yes
#guard !checkPair identityQuery constantQuery bit
#guard checkPair identityQuery identityQuery yes

#check pair_finite_iff
#check pair_conditions
#check pair_complete
#check pair_maximum
#check comparePair

-- The two-point test misses the difference for four queries.
-- At three points evaluate the specific witness, avoiding enumeration of
-- the 2^27 possible observer functions.
def winner (n : Nat) : Bool :=
  let v := Many.pack (Many.model n) n (Many.code n)
  let g := Many.env (Many.model_ground n) v
  Sum.elim (fun _ => true) (fun _ => false) (((Many.test n).inst (Many.model n)).eval g)

#guard (Many.edges 3).length == 3
#guard testModel bits_ground (Many.test 3) no
#guard winner 3
#guard winner 4

#check Many.bitsMissThree
#check Many.detects_iff
#check Many.witness
#check Many.distinct
#check Many.unbounded

-- One instance alone cannot reflect. In each example a new hypothesis
-- produces 0 but the two tags are different in the original context.
open P15.SyntaxRel P15.Tm

example : BetaEta ((yes (Γ := Γ₀)).inst (replaceAtom 0 .zero))
    ((no (Γ := Γ₀)).inst (replaceAtom 0 .zero)) ∧ ¬ BetaEta (yes (Γ := Γ₀)) no := by
  refine ⟨(absent_branch 0).mp ?_,differentAtSource⟩
  exact .zeroη rfl (app (var (.vs .vz)) (var .vz)) _ _

example : BetaEta ((yes (Γ := Γ₁)).inst (replaceAtom 0 (addPoint 0)))
    ((no (Γ := Γ₁)).inst (replaceAtom 0 (addPoint 0))) ∧ ¬ BetaEta (yes (Γ := Γ₁)) no := by
  refine ⟨(present_branch 0).mp ?_,?_⟩
  · exact .zeroη rfl (app (var (.vs .vz)) (var .vz)) _ _
  · intro h
    have e := eta_finite h allZero (fun _ => trivial)
      (Env.push (A := .arr .zero .zero) .nil id)
    cases e

-- The one-atom arrow problem retains an unbounded size parameter.
-- Even with just one variable and no tags in the result, size two fails.
example : Simple (.arr (.arr Z Z) Z) := .arr (.arr .point .point) .point
example : AtBits (lam thrice) (lam once) := by
  intro g
  funext f
  exact cube f (g .vz)

example : ¬ FiniteEq (lam thrice) (lam once) := by
  intro p
  have k := p triple triple_ground (Env.push (A := three) .nil (.inl ()))
  exact threeDetect (congrFun k cycle)

#guard (replaceAtom 0 (addPoint 0) 0 == Ty.sum .one X)
#guard (replaceAtom 0 .zero 0 == Ty.zero)
#guard (addPoint 0 == Ty.sum .one X)
#guard (replaceAtom 0 .zero 1 == Y)
#guard (bundle [0,1] == Ty.sum X (.sum Y .one))

#check P15.SyntaxRel.fundamental
#check P15.SyntaxRel.reflect
#check present_branch
#check absent_branch
#check atomCase_iff
#check fixed_iff_point
#check fixed_iff_arrow
#check maximum_iff_arrow

-- A case with an internal atom Y and an empty type disappears.
def auxiliary : Tm [Z] Z :=
  split (left (var .vz) : Tm [Z] (.sum Z (.prod .zero Y)))
    (var .vz) (abort (fst (var .vz)))

example : LongForms.HasForm auxiliary := by
  apply LongForms.normalize _ _ .point
  intro B v
  cases v with
  | vz => exact .point
  | vs w => cases w

-- Normalization does not give uniqueness. Testing b with identical
-- leaves is a long form, as is the constant function.
def redundant : Tm [Z] (.arr two two) := lam (iteTm (var .vz) yes yes)
example : LongForms.Long redundant := .abs .tag (.test (.inr rfl) (.head .vz .tag) .yes .yes)
example : LongForms.Long (lam yes : Tm [Z] (.arr two two)) := .abs .tag .yes
example : BetaEta redundant (lam yes) := by
  apply lamCongr
  apply sum_cases
  · exact iteLeft (var .vz : Tm [.one,Z] .one) yes yes
  · exact iteRight (var .vz : Tm [.one,Z] .one) yes yes

#check LongForms.normalize
#check LongForms.fixed_iff_long
#check LongForms.maximum_iff_long

open P15.Guarded

-- The only output atom is X. Y occurs in a domain and the whole
-- context, including any higher-order Boolean observers, is arbitrary.
abbrev deepOutput := Ty.arr (.arr (.arr Y X) Y) (.sum X (.prod two (.arr Y X)))
example : CaseAt 0 deepOutput := by
  apply single_target
  simp [targets]

example (s t : Tm Γ two) (i : Nat) (h : Both i s t) : BetaEta s t :=
  boolean_atomCase s t i h.1 h.2

#guard targets deepOutput == [0,0]
#guard targets (.arr (.arr X Y) (.sum X Y)) == [0,1]
#guard targets (.arr (.arr X Y) two) == []
#guard parts (.arr X (.sum .one Y)) == [X,.sum .one Y,.one,Y]

#check Guarded.explore
#check Guarded.reflect_yes
#check Guarded.boolean_atomCase
#check Guarded.recover_sum
#check Guarded.single_target
#check Guarded.atomCase_iff_other
#check Guarded.maximum_iff_other

-- A path that observes the third and first iterates. The head
-- variable for the two calls is the same fresh predicate.
abbrev seenIters := Ty.arr Z two :: iters
def observeIter (x : Tm iters Z) : Tm seenIters two := app (var .vz) x.wk
def iterPath : Tm seenIters two :=
  iteTm (observeIter thrice) (iteTm (observeIter once) no yes) no

example : Tracking.Path iterPath := by
  have z : LongForms.Long (var (.vs (.vs .vz)) : Tm seenIters Z) :=
    .point (.head _ .point)
  have f : LongForms.Head (var (.vs .vz) : Tm seenIters (.arr Z Z)) :=
    .head _ (.arr .point .point)
  have k : LongForms.Head (var .vz : Tm seenIters (.arr Z two)) :=
    .head _ (.arr .point .tag)
  have x : LongForms.Long (once.wk (B := .arr Z two)) := .point (.arg f z)
  exact .left (.arg k (.point (.arg f (.point (.arg f x)))))
    (.right (.arg k x) .start)

example : ¬ BetaEta (observeIter thrice) (observeIter once) := by
  intro h
  apply distinct
  apply Tracking.simple_cancel _ Simple.point h
  intro B j
  cases j with
  | vz => exact .arr .point .point
  | vs k => cases k with
    | vz => exact .point
    | vs v => cases v

#guard testModel bits_ground iterPath no
#guard !testModel triple_ground iterPath no
#guard Tracking.mark two 1 == Ty.prod Y two
#guard Tracking.Label two (.arr Z (.arr (.arr Z two) Z)) == Ty.arr Z (.arr (.arr Z two) two)

#check Tracking.track
#check Tracking.Seen.compare
#check Tracking.solves
#check Tracking.simple_cancel
#check Tracking.fixed_iff_boolean
#check Tracking.fixed_iff_tree
#check Tracking.maximum_iff_cancel
#check Tracking.maximum_iff_paths

-- The premise of each branch is an ordinary open equation.
-- No simple type, sign, point, or finite model premise is present.
example (s t : Tm Γ A) (i : Nat)
    (hp : BetaEta (s.wk (B := .atom i)) t.wk)
    (hn : BetaEta (s.wk (B := neg (.atom i))) t.wk) :
    BetaEta s t := Tracking.atomCase s t i hp hn

example (s t : Tm Γ A)
    (h : BetaEta (app (var .vz : Tm (.arr A two :: Γ) _) s.wk)
      (app (var .vz) t.wk)) : BetaEta s t := Tracking.cancellation h

-- Distinct result atom. The mixed reply by f requires X, whereas
-- the mixed reply by g requires a refutation of X.
example (f : Tm Γ (Probes.Observer X)) (g : Tm Γ (Probes.Observer (neg X)))
    (s t : Tm Γ Y) :
    BetaEta (iteTm (Probes.passes f) (iteTm (Probes.passes g) s t) t) t := by
  apply Tracking.atomCase _ _ 0
  · have c : Tm Γ (.arr (neg X) (.arr X .zero)) :=
      lam (lam (app (var (.vs .vz)) (var .vz)))
    rw [ite_wk,ite_wk]
    have h := Probes.firstFails c g
    exact (LongForms.ite_congr _ ((iteScrut _ _ h).trans (iteRight _ _ _)) (.refl _)).trans
      (Tracking.stay _ _)
  · have c : Tm Γ (.arr X (.arr (neg X) .zero)) :=
      lam (lam (app (var .vz) (var (.vs .vz))))
    rw [ite_wk]
    exact (iteScrut _ _ (Probes.firstFails c f)).trans (iteRight _ _ _)

-- The two possible payloads have different types. A route must
-- project the corresponding field and need not read a fallback.
abbrev branchesY := Ty.sum (.arr X Y) Y
abbrev leftRoute : Tracking.Route [X,.arr X Y] 1 branchesY :=
  .inL (var (.vs .vz)) (.arg (var .vz) .done)
abbrev rightRoute : Tracking.Route [Y] 1 branchesY := .inR (var .vz) .done

#guard Tracking.Fields branchesY == Ty.prod (.arr X two) two
#guard Tracking.Fields (Ty.arr Y branchesY) == Ty.arr Y (.prod (.arr X two) two)
#guard testModel bits_ground
  (leftRoute.read .ids (pair (lam yes) no)) yes
#guard testModel bits_ground
  (rightRoute.read .ids (pair (lam yes) no)) no

#check Tracking.Along.cover
#check Tracking.preserve
#check Tracking.coverage
#check Tracking.second_pass
#check Tracking.record_match
#check Tracking.compare_access
set_option pp.explicit true in
#print P15.Tracking.Cancellation
set_option pp.explicit true in
#print P15.AtomCase
#check Tracking.cancellation
#check Tracking.atomCase
#check Tracking.maximum_iff_fixed
#check Tracking.maximum_iff_paths_only

namespace TraceExample
open P15.Samples P15.SyntaxRel
abbrev H := (Z.arr two).arr two
abbrev P := [H,Z]
def h : Tm P H := var .vz
def inner : Tm P two := app h (lam yes)
def outer : Tm P two := app h (lam (iteTm inner.wk yes no))
def wanted := iteTm outer (iteTm inner no yes) no

-- Give the two predicates different replies at the same named Z.
def lt : Test P allOne (Z.arr two) := ((.vs .vz,()),Sum.inl ())
def rt : Test P allOne (Z.arr two) := ((.vs .vz,()),Sum.inr ())
def l : Samples.Row P allOne H := ([lt],Sum.inr ())
def r : Samples.Row P allOne H := ([rt],Sum.inl ())
def rows : Rules P allOne
  | _, .vz => [l,r]
  | _, .vs .vz => []

theorem valid : Valid rows := by
  intro A x
  cases x with
  | vz =>
    intro s u t v
    change s ∈ [l,r] at u
    change t ∈ [l,r] at v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u v
    rcases u with rfl | rfl <;> rcases v with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl ⟨lt,rt,List.mem_cons_self,List.mem_cons_self,rfl,by intro k; cases k⟩
    · exact Or.inl ⟨rt,lt,List.mem_cons_self,List.mem_cons_self,rfl,by intro k; cases k⟩
    · exact Or.inr rfl
  | vs y =>
    cases y with
    | vz => intro _ w; cases w
    | vs z => cases z

def init : Store P allOne
  | _, .vz => fun _ => Sum.inl ()
  | _, .vs .vz => ()

def idP : Ren P P := fun _ x => x
theorem ok : Trace rows idP wanted (.test ((),Sum.inl ())) := by
  apply Trace.left
  · apply Trace.bit
    apply Trace.apply (.name .vz r (List.mem_cons_of_mem _ List.mem_cons_self))
    intro i u
    obtain rfl := List.mem_singleton.mp u
    apply Trace.abs
    apply Trace.right _ .no
    apply Trace.bit
    apply Trace.apply (.name (.vs .vz) l List.mem_cons_self)
    intro j w
    obtain rfl := List.mem_singleton.mp w
    exact .abs _ .yes
  · apply Trace.right _ .yes
    apply Trace.bit
    apply Trace.apply (.name .vz l List.mem_cons_self)
    intro i u
    obtain rfl := List.mem_singleton.mp u
    exact .abs _ .yes

example : ¬ FiniteEq wanted no :=
  not_finite ⟨P,allOne,(fun _ => trivial),init,rows,idP,valid,ok⟩

def model := pull (solve (M := allOne) (fun _ => trivial) rows init) idP
def result (p : Tm P two) : Bool :=
  match (p.inst allOne).eval model with
  | .inl _ => true
  | .inr _ => false

#guard result wanted
#guard !result inner
#guard result outer
#guard bound P == 3
#check Samples.realize
#check Samples.Trace.sound
#check Samples.infeasible
#check Samples.fixed_iff_traces
#check Samples.maximum_iff_traces
#check P15.Descent.tables
end TraceExample

-- This is an existence theorem over finite types. Evaluating its
-- exhaustive listings would be much more costly than checking the proof.
#check P15.Coordinates.separate
#check P15.Colours.fresh
#check P15.Colours.extend
#check P15.Colours.same_colour
#check P15.Colours.unique

example (d : Listing T) (c : Listing C) (a : T) (f : (Fin 0 → Bool) → C) :
    ∃ v : Colours.Vertex 0 T C, v.1.1 = a ∧
      ∀ s, Colours.colour d c v (fun i : Fin 0 => i.elim0) s = f s := by
  obtain ⟨v,w,_,b⟩ := Colours.extend d c (Nat.le_refl 0) (fun i => i.elim0)
    (fun i => i.elim0) a f
  exact ⟨v,w,b⟩

namespace DiagramExample
open P15.Diagrams

-- A Boolean variable p and a test h on Booleans. Rank zero can
-- ask p. Rank one can also ask h(false) and h(true).
def W : World := ⟨Bool,Coordinates.bool,fun b => if b then .arr two two else two⟩
def p : Key 0 W := ⟨two,⟨false,rfl⟩,()⟩
def test (b : Bool) : Key 1 W := ⟨.arr two two,⟨true,rfl⟩,b,()⟩
def high : Face 2 W :=
  ⟨1,by decide,W,Map.id W,fun k => @decide _ (((keys 1 two).list W).eq k (test true))⟩
def low (b : Bool) : Face 2 W := ⟨0,by decide,W,Map.id W,fun _ => b⟩
def result := Face.glue [high,low false]

#guard result (high.inc (test true))
#guard !result (high.inc (test false))
#guard !result ((low false).inc p)

-- Requiring true at p would contradict the high face.
example : ¬ Face.Compatible [high,low true] := by
  intro h
  have eq := (Face.agree_iff high (low true)).mp
    (h high (by simp) (low true) (by simp)) ((step 0 two).app W p) p rfl
  cases eq

#check Diagrams.step
#check Diagrams.attach_natural
#check Diagrams.Link.attach
#check Diagrams.lift_shared
#check Diagrams.Tower.mixed
#check Diagrams.Face.extension
#check Diagrams.least
#check Diagrams.Least.map
end DiagramExample

namespace BlockExample
open P15.Diagrams

abbrev A := Ty.arr two (.arr two two)
def constTable (b : Bool) : (table (keys 1) A).Obj DiagramExample.W := fun _ _ => b

example (d : Diagram 1 DiagramExample.W) :
    ∃ e : Diagram 1 (finish DiagramExample.W A),
      e ∘ (keys 1 two).up (embed DiagramExample.W A) = d ∧
      probe (keys 1) DiagramExample.W A (constTable true) e ≠
        probe (keys 1) DiagramExample.W A (constTable false) e := by
  apply Diagrams.separate
  intro h
  have e : true = false := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  cases e

#check Diagrams.Least.unique
#check Diagrams.separate
#check Diagrams.probe_map
#check Diagrams.probe_link
#check Diagrams.tabulate
#check Diagrams.probe_ext
end BlockExample

namespace RepresentationExample
open P15.Diagrams P15.SyntaxRel

-- On one Boolean name and no other variables, prescribe a function
-- of both the initial diagram and the new Boolean argument.
def W := oneName two
def env : Env [two] W
  | _, .vz => ⟨(),rfl⟩
  | _, .vs i => nomatch i

theorem onto : Onto env := by
  rintro A ⟨⟨⟩,p⟩
  change two = A at p
  subst A
  exact ⟨.vz,rfl⟩

def x : Key 0 W := ⟨two,⟨(),rfl⟩,()⟩
def y : Key 0 (W.add (oneName two)) := ⟨two,⟨.inr (),rfl⟩,()⟩
def target (d : Diagram 0 W) : (table (keys 0) (.arr two two)).Obj W :=
  fun v => d x != attach (keys 0 two) W (oneName two) d v y

example : ∃ p : Program [two] 0 (.arr two two), ∀ d, run env p d = target d :=
  represent onto (fun _ => Simple.tag) (.arr .tag .tag) target

-- The exclusive-or term has precisely this table even at rank zero.
def exclusive : Program [two] 0 (.arr two two) :=
  ⟨_,.abs .tag (.test (.inr rfl) (.head (.vs .vz) .tag)
      (.test (.inr rfl) (.head .vz .tag) .no .yes)
      (.test (.inr rfl) (.head .vz .tag) .yes .no))⟩

theorem xor_table (d : Diagram 0 W) : run env exclusive d = target d := by
  funext v
  let X := oneName two
  let F := keys 0 two
  let a := attach F W X d v
  change (if a (F.up (old W X) x) then
            (if a y then false else true) else (if a y then true else false)) = (d x != a y)
  have h : a (F.up (old W X) x) = d x := attach_old F W X d v x
  rw [h]
  cases d x <;> cases a y <;> rfl

def ask (p q : Bool) : Bool := run env exclusive (fun _ => p) (fun _ => q)
#guard !ask false false
#guard ask false true
#guard ask true false
#guard !ask true true

#check Diagrams.rank_exists
#check Diagrams.Ranked.form
#check Diagrams.Ranked.read_map
#check Diagrams.Ranked.read_raise
#check Diagrams.uniform
#check Diagrams.represent
#print Diagrams.Represents
#print Diagrams.Uniform
end RepresentationExample

namespace GuardExample
open P15.Diagrams P15.SyntaxRel P15.LongForms P15.Tm

-- b is true, F (λx. if b then x else false) is true, F (λx. x) is false.
-- The argument tables agree under the first requirement.
abbrev H := Ty.arr (.arr two two) two
abbrev G := [two,H]
def flag : Tm G two := var .vz
def f : Tm G H := var (.vs .vz)
def body : Tm (two :: G) two := iteTm (var .vz) yes no
def u : Tm G (.arr two two) := lam (iteTm flag.wk body no)
def v : Tm G (.arr two two) := lam body
def query : Tm G two :=
  iteTm flag (iteTm (app f u) (iteTm (app f v) no yes) no) no

def rb : Ranked 0 false body := .test (.inr rfl) (.head .vz .tag) .yes .no
def ru : Ranked 0 false u := .abs .tag (.test (.inr rfl) (.head (.vs .vz) .tag) rb .no)
def rv : Ranked 0 false v := .abs .tag rb
def rf : Ranked 1 true f := .head (.vs .vz) (.arr (.arr .tag .tag) .tag)
def test : Ranked 1 false query :=
  .test (.inr rfl) (.head .vz .tag)
    (.test (.inr rfl) (.arg rf ru) (.test (.inr rfl) (.arg rf rv) .no .yes) .no) .no

theorem blocked (d : Diagram 1 (namesOf G)) : test.read (assignNames G) d = false := by
  let e := assignNames G
  let z : Key 0 (namesOf G) := pack 0 (e .vz) two ()
  let F := keys 0 two
  let X := oneName two
  let call := fun (x : (table (keys 0) (.arr two two)).Obj (namesOf G)) =>
    d (rf.read e d two (x,()))
  change (if cut d z then
    (if call (ru.read e (cut d)) then
      (if call (rv.read e (cut d)) then false else true) else false) else false) = false
  cases h : cut d z with
  | false => rfl
  | true =>
    have same : ru.read e (cut d) = rv.read e (cut d) := by
      funext a
      let d' := attach F (namesOf G) X (cut d) a
      let y := rb.read (e.push two) d'
      change (if d' (F.up (old _ X) z) then y else false) = y
      have b : d' (F.up (old _ X) z) = true := (attach_old F _ X _ a z).trans h
      rw [b]; rfl
    rw [same]
    cases call (rv.read e (cut d)) <;> rfl

theorem names : Naming (assignNames G) := by
  apply naming
  intro A x
  cases x with
  | vz => exact .tag
  | vs y =>
    cases y with
    | vz => exact .arr (.arr .tag .tag) .tag
    | vs w => cases w

example : BetaEta query no := reflect_all names test .no blocked

example : ¬ Samples.accepts query := by
  intro h
  obtain ⟨d,r⟩ := diagram_of_trace names test h
  have k : false = true := (blocked d).symm.trans r
  cases k

#check Diagrams.same_call
#check Diagrams.cover_sound
#check Diagrams.reflect_all
#check Diagrams.equation_or_difference
#check Diagrams.refute_or_accept
#check Diagrams.diagram_of_trace
#print Diagrams.DiagramAcceptance
#check Diagrams.fixed_of_diagrams
#check Diagrams.maximum_of_diagrams
end GuardExample

namespace ExtensionExample
open P15.Diagrams

-- One fixed diagram, with a different embedding for each prescribed input.
example : ∃ (U : World) (d : Diagram 1 U), ∀ r : Diagram 1 (namesOf GuardExample.G),
    ∃ f : Map (namesOf GuardExample.G) U, d ∘ (keys 1 two).up f = r := by
  let T : World := ⟨Bool,Coordinates.bool,fun b => if b then GuardExample.H else two⟩
  obtain ⟨d,h⟩ := Network.universal (keys 1 two) T 1
  refine ⟨_,d,fun r => h.start ?_ (by decide) r⟩
  intro A m
  simp only [GuardExample.G,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

-- The empty old world needs no selector slots.
example : ∃ (U : World) (d : Diagram 0 U), ∀ b : Bool, ∃ x : Key 0 U, d x = b := by
  obtain ⟨d,h⟩ := Network.universal (keys 0 two) (oneName two) 0
  refine ⟨_,d,?_⟩
  intro b
  obtain ⟨f,a⟩ := h.start (Γ := [two])
    (by intro A m; obtain rfl := List.mem_singleton.mp m; exact ⟨(),rfl⟩)
    (by decide) (fun _ => b)
  let x := pack 0 (assignNames [two] .vz) two ()
  exact ⟨_,congrFun a x⟩

#check Diagrams.needs_new
#check Diagrams.Decoder.assemble
#check Diagrams.Network.universal
#print Diagrams.Universal
#check Diagrams.Universal.down
#check Diagrams.Universal.start
#check Diagrams.Universal.block
end ExtensionExample

namespace SolutionExample
open P15.Diagrams P15.SyntaxRel TraceExample

def checkReads {Γ A n} {s t : Tm Γ A} (c : ∀ ⦃B⦄, Var Γ B → Simple B)
    (i : Ranked n false s) (j : Ranked n false t) : Bool :=
  match decideRanked c i j with
  | .isTrue _ => true
  | .isFalse _ => false

-- No supplied valuation or proof of inequivalence.
theorem guardSimple : ∀ ⦃B⦄, Var GuardExample.G B → Simple B :=
  fun _ x => (assignNames _ x).property ▸ GuardExample.names.simple (assignNames _ x).val
#guard checkReads guardSimple GuardExample.test .no
#guard !checkReads guardSimple GuardExample.test .yes
#guard !checkReads guardSimple GuardExample.ru GuardExample.rv

-- At the empty context all argument types must come from the result.
-- The two projections already differ at rank zero.
def proj1 : Ranked 0 false first.lam.lam :=
  .abs .point (.abs .point (.point (.head .vz .point)))
def proj2 : Ranked 0 false second.lam.lam :=
  .abs .point (.abs .point (.point (.head (.vs .vz) .point)))

#guard !checkReads (Γ := []) (fun _ v => nomatch v) proj1 proj2
#guard checkReads (Γ := []) (fun _ v => nomatch v) proj2 proj2

example : ∃ M, GroundMap M ∧
    ¬ Agree emptyAtoms (first.lam.lam.inst M) (second.lam.lam.inst M) := by
  have c : ∀ ⦃B⦄, Var [] B → Simple B := fun _ v => nomatch v
  obtain ⟨M,m,h⟩ := bounded_complete c (.arr .point (.arr .point .point)) 0
  refine ⟨M,m,?_⟩
  intro eq
  exact variablesSeparated (candidate true) (lam_injective (lam_injective (h proj1 proj2 eq)))

-- Rank zero remains a corollary, even with no free variables.
example : Samples.accepts (yes (Γ := [])) :=
  Diagrams.realize (fun _ x => nomatch x) (Ranked.yes (n := 0)) (fun _ => false) rfl

-- The head occurs again inside its argument. All bits can be true.
def nested : Ranked 2 false (iteTm outer yes no) :=
  .test (.inr rfl)
    (.arg (.head .vz (.arr (.arr .point .tag) .tag))
      (.abs .point (.test (.inr rfl)
        (.arg (.head (.vs .vz) (.arr (.arr .point .tag) .tag)) (.abs .point .yes))
        .yes .no))) .yes .no

theorem simple : ∀ ⦃A⦄, Var P A → Simple A := by
  intro A v
  cases v with
  | vz => exact .arr (.arr .point .tag) .tag
  | vs w =>
    cases w with
    | vz => exact .point
    | vs z => cases z

example : Samples.accepts (iteTm outer yes no) :=
  Diagrams.realize simple nested (fun _ => true) rfl

-- No separate point of Z in the context of this higher-order call.
example : Samples.accepts (iteTm (app GuardExample.f GuardExample.v) yes no) :=
  Diagrams.realize (fun _ x => (assignNames _ x).property ▸
      GuardExample.names.simple (assignNames _ x).val)
    (.test (.inr rfl) (.arg GuardExample.rf GuardExample.rv) .yes .no) (fun _ => true) rfl

example : P15.AtomCase ∧ P15.Transfer.FixedReflection :=
  ⟨Tracking.atomCase,Diagrams.fixedReflection⟩

example (R : Rel) (h : Candidate R) : Included R BetaEta := fullMaximum.2 R h
example : Maximal BetaEta := fullMaximum.maximal
example : FiniteCompleteness := maximum_iff_finite.mp fullMaximum
example : Reflection := reflection_iff_finite.mpr (maximum_iff_finite.mp fullMaximum)

#check Diagrams.Matches.shared
#check Diagrams.Describes.unique
#check Diagrams.model
#check Diagrams.simulation
#check Diagrams.realize_bounded
#check Diagrams.representatives
#check Diagrams.realize_rank
#check Diagrams.bounded_complete
#check Diagrams.reads_iff
#check Diagrams.decideRanked
#print axioms P15.Diagrams.bounded_complete
#print axioms P15.Diagrams.decideRanked
#check Diagrams.realize
#check Diagrams.diagramAcceptance
#print P15.Transfer.FixedReflection
#print P15.Maximum
#print P15.Candidate
#check Diagrams.fixedReflection
#check Diagrams.fullMaximum
#print axioms P15.Tracking.atomCase
#print axioms P15.Diagrams.fixedReflection
#print axioms P15.Diagrams.fullMaximum
end SolutionExample

-- Both branches are constructive in Prop. A separator uses beta
-- only for the two final conversions. No assumption on the context.
example {Γ A} {s t : Tm Γ A} (h : ¬ BetaEta s t) :
    ∃ M, GroundMap M ∧ ∃ c : Hole (ctx M Γ) (A.inst M) [] two,
      Beta (c.plug (s.inst M)) yes ∧ Beta (c.plug (t.inst M)) no := by
  obtain ⟨M,m,⟨w⟩⟩ := Witness.positive h
  exact ⟨M,m,w.hole,w.l,w.r⟩

example {R : Rel} (h : Theory R) (a : Ambiguous R) {Γ A} {s t : Tm Γ A}
    (p : R s t) (u : ¬ BetaEta s t) : Total R := Witness.collapse h a p u

#check Witness.reflect
#check Witness.joint
#check Witness.finite
#check Witness.alternative
#check Witness.positive
#check Witness.collapse
#print axioms P15.Witness.alternative
#print axioms P15.Witness.positive
#print axioms P15.Witness.collapse

namespace ExtractExample
open P15.Searching

theorem emptyDifferent : ¬ BetaEta (yes (Γ := Γ₁)) no := by
  intro e
  have h := (candidate_contextual (candidate true) e allZero (fun _ => trivial) emptyCloses)
  exact different false (emptySeparates.1.symm.trans (h.trans emptySeparates.2))

def empty := separator (yes (Γ := Γ₁)) no emptyDifferent
def nonempty := separator (yes (Γ := Γ₀)) no differentAtSource
def iteration := separator thrice once Boundary.distinct

#guard empty.size == 0
#guard nonempty.size == 1
#guard (separator first second (variablesSeparated (candidate true))).size == 2
#guard iteration.size == 3

-- Run both sides in the closing context actually returned by the search.
def observes {Γ A} (s t : Tm Γ A) (d : Result s t) : Bool :=
  let M := trial d.size d.mask
  let k := d.certificate.hole
  match P15.run (k.plug (s.inst M)), P15.run (k.plug (t.inst M)) with
  | .inl _, .inr _ => true
  | _, _ => false

#guard observes _ _ empty
#guard observes _ _ nonempty
#guard observes _ _ iteration

#check Searching.separator
#print axioms P15.Searching.separator
end ExtractExample

namespace CategoricalExample
universe u v

-- Expand the semantic conclusion. No η laws are required of R.
example (R : Rel) (h : Candidate R) {Γ A} {s t : Tm Γ A} (p : R s t)
    (C : BCCC.{u,v}) (V : Nat → C.Obj) : C.den V s = C.den V t :=
  simpson.{u,v}.2 R h p C V

-- Check both universe orders, and disjointness of the Boolean tags.
example : Categorical.{0,1} = Categorical.{1,0} :=
  identification.trans identification.symm

example : ¬ Categorical.{u,v} (yes (Γ := [])) no := by
  rw [identification]
  exact different true

-- Reuse a computed separator in an arbitrary non-preorder.
example (C : BCCC) (h : ¬ C.Thin) (V : Nat → C.Obj) :
    let d := ExtractExample.iteration
    let U := C.reassign V (Searching.trial d.size d.mask)
    C.den U thrice ≠ C.den U once :=
  ExtractExample.iteration.certificate.distinguishes C h V

set_option pp.universes true in
#print Categorical
#print BCCC.Valid
#print BCCC.Thin
#check BCCC.sound
#check BCCC.total_iff
#check BCCC.sets_nonThin
#check BCCC.completeness
#check identification
#check simpson
#check simpson_maximal
set_option pp.universes true in
#check BCCC.exact_theory
#check Separator.distinguishes
#check uniform_separation
#print axioms P15.BCCC.sound
#print axioms P15.BCCC.completeness
#print axioms P15.identification
#print axioms P15.simpson
#print axioms P15.uniform_separation
end CategoricalExample

-- Arbitrary finite carriers, including the empty set.
example : Nonempty (Listing Empty) :=
  (listing_iff_bijection Empty).mpr ⟨0,Empty.elim,Fin.elim0,
    fun x => Empty.elim x,fun i => Fin.elim0 i⟩

example : Maximum finiteSets.Valid := by
  rw [finiteSets_exact.{0,0}]
  exact simpson

#check listing_iff_bijection
#check finiteSets_nonThin
#check finiteSets_exact
#check finiteSets_ground
#print axioms P15.listing_iff_bijection
#print axioms P15.finiteSets_exact
#print axioms P15.finiteSets_ground

namespace RefereeChecks
universe u v

-- The conditional deduction can be used at unequal universe levels.
example (h : Reflection) : Maximum Categorical.{0,1} ∧
    Closed.Maximum (Closed.restrict Categorical.{0,1}) :=
  simpson_of_closed_reflection (fun _ _ _ e => h e)

#check Closed.maximum_of_finite
#check Local.maximum_of_closed
#check Closed.syntactic
#check simpson_of_closed_reflection
#print axioms P15.simpson_of_closed_reflection

-- A closed-term competitor is a relation on typed closed pairs only.
-- Give its hypotheses directly, using plain β and closed functions.
example (R : Closed.Relation)
    (b : ∀ ⦃A⦄ ⦃x y : Tm [] A⦄, Reduction.Plain x y → R x y)
    (r : ∀ ⦃A⦄ ⦃x y : Tm [] A⦄, R x y → R y x)
    (j : ∀ ⦃A⦄ ⦃x y z : Tm [] A⦄, R x y → R y z → R x z)
    (o : ∀ ⦃A B⦄ (f : Tm [] (.arr A B)) ⦃x y : Tm [] A⦄, R x y → R (.app f x) (.app f y))
    (m : ∀ M : Assignment, ∀ ⦃A⦄ ⦃x y : Tm [] A⦄, R x y → R (x.inst M) (y.inst M))
    (d : ∃ (A : Ty) (x y : Tm [] A), ¬ R x y)
    {A} {s t : Tm [] A} (e : R s t) (C : BCCC.{u,v}) (V : Nat → C.Obj) :
    C.den V s = C.den V t := by
  have c : Closed.Candidate R :=
    ⟨⟨fun _ _ _ p => b (Reduction.beta_iff.mp p),r,j,o⟩,m,d⟩
  exact Closed.simpson.{u,v}.2 R c e C V

-- A closed result can hide an atom inside a discarded function.
-- No request to instantiate that atom is needed.
def hidden : Tm [] two :=
  .app (.lam (yes (Γ := [.arr (.atom 7) (.atom 7)]))) (.lam (.var .vz))

theorem hidden_beta : Reduction.Plain hidden yes := .redex (.app _ _)

example (R : Closed.Relation) (h : Closed.Congruence R)
    (d : ¬ R yes no) : ¬ R hidden no := by
  intro p
  have k := beta_subset true (Reduction.beta_iff.mpr hidden_beta)
  exact different true (k.symm.trans (Closed.at_ground h d p ⟨trivial,trivial⟩))

-- Testing only single replacements in closed equations also bounds open equations.
example {R : Rel} (h : Theory R) (a : Closed.Step (Closed.restrict R))
    (d : Consistent R) : Included R (Categorical.{1,0}) :=
  Local.single_atom h a d

-- Removing both structural weakening and closed nontriviality breaks maximality.
example : Local.exampleRel (yes (Γ := [])) no ∧ ¬ Local.exampleRel (yes (Γ := [.one])) no :=
  ⟨.inl rfl,Local.example_open⟩

#print Closed.Congruence
#print Closed.Typical
#print Closed.Consistent
#print Closed.Maximum
#print Closed.Step
#check Closed.nontotal_iff
#check Closed.absorb
#check Closed.simpson
#check Local.consistency
#check Local.maximum
#check Local.single_atom
#check Local.boundary
#check Reduction.beta_iff
#print axioms P15.Closed.simpson
#print axioms P15.Local.maximum
#print axioms P15.Local.single_atom
#print axioms P15.Local.boundary
#print axioms P15.Reduction.beta_iff
end RefereeChecks

-- Audit the compiled proof dependencies, independently of the module imports.
-- Traverse generated declarations too, then count only names in audit.json.
open Lean in
run_cmd do
  let env ← getEnv
  let .ok inventory := (Json.parse (← IO.FS.readFile "audit.json")).bind Json.getObj?
    | throwError "cannot read audit.json"
  for root in [``P15.simpson, ``P15.Closed.simpson, ``P15.simpson_of_closed_reflection,
      ``P15.Witness.alternative] do
    let mut todo := [root]
    let mut used : NameSet := {}
    let mut count := 0
    while !todo.isEmpty do
      let n :: tail := todo | break
      todo := tail
      if used.contains n then continue
      let some i := env.getModuleIdxFor? n | continue
      if !(`P15).isPrefixOf env.header.moduleNames[i.toNat]! then continue
      let some info := env.find? n | throwError "missing declaration {n}"
      used := used.insert n
      if inventory.contains n.toString then count := count + 1
      for dep in info.getUsedConstantsAsSet do
        todo := dep :: todo
    let conditional := root == ``P15.simpson_of_closed_reflection
    let separator := root == ``P15.Witness.alternative
    for n in [``P15.Samples.trace_of_model, ``P15.Samples.witness, ``P15.Diagrams.maximum_of_diagrams] do
      if used.contains n then throwError "{root} uses the trace detour through {n}"
    for n in [``P15.Diagrams.bounded_complete, ``P15.Witness.reflect, ``P15.Tracking.atomCase] do
      if used.contains n == conditional then throwError "unexpected dependency of {root} on {n}"
    if !conditional && used.contains ``P15.simpson_of_closed_reflection then
      throwError "{root} uses the conditional argument"
    if !separator then
      for n in [``P15.Closed.maximum_of_finite, ``P15.Local.maximum_of_closed] do
        unless used.contains n do throwError "{root} bypasses {n}"
    IO.println s!"{root} reaches {count} named declarations (including itself)"
