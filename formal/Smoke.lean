import P15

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
