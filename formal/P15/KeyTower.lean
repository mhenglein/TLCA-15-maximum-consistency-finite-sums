import P15.TypedKeys

/-! Structural keys and their canonical embeddings from one rank
    to the next. Each diagram is just a bit per Boolean key. The
    argument of a call is read one rank down. Consecutive binders
    use consecutive extensions, one new name at a time. -/
namespace P15.Diagrams

def oneName (A : Ty) : Block := ⟨Unit,Listing.unit,fun _ => A⟩

def outputs (K : Ty → Family) (b : Ty) : Family :=
  if b = two then Family.const Coordinates.bool else K b

def table (K : Ty → Family) : Ty → Family
  | .arr A B => ((K two).fresh (oneName A)).tables ((table K B).add (oneName A))
  | b => outputs K b

def last (b t : Ty) : Family :=
  if b = t then Family.const Listing.unit else Family.const Listing.empty

def inputs (D : Ty → Family) (b : Ty) : Ty → Family
  | .arr A B => (D A).pair (inputs D b B)
  | t => last b t

def heads (D : Ty → Family) (b : Ty) : Family := calls (inputs D b)

abbrev bottom (_ : Ty) := Family.const Listing.empty

def keys : Nat → Ty → Family
  | 0 => heads bottom
  | n+1 => heads (table (keys n))

abbrev Diagram (n : Nat) (S : World) := Bits (keys n two) S

variable {K J : Ty → Family}

def outputMap (p : ∀ A, Link (K A) (J A)) (b : Ty) : Link (outputs K b) (outputs J b) := by
  unfold outputs
  by_cases h : b = two
  · rw [if_pos h,if_pos h]; exact Link.id _
  · rw [if_neg h,if_neg h]; exact p b

def tableMap (p : ∀ A, Link (K A) (J A)) : ∀ A, Link (table K A) (table J A)
  | .arr A B => ((p two).fresh (oneName A)).tables ((tableMap p B).add (oneName A))
  | .atom i => outputMap p (.atom i)
  | .one => outputMap p .one
  | .zero => outputMap p .zero
  | .prod A B => outputMap p (.prod A B)
  | .sum A B => outputMap p (.sum A B)

def inputMap (p : ∀ A, Link (K A) (J A)) (b : Ty) :
    ∀ A, Link (inputs K b A) (inputs J b A)
  | .arr A B => (p A).pair (inputMap p b B)
  | .atom _ | .one | .zero | .prod _ _ | .sum _ _ => Link.id _

def headMap (p : ∀ A, Link (K A) (J A)) (b : Ty) : Link (heads K b) (heads J b) :=
  Link.calls (inputMap p b)

/-- The old nullary heads stay nullary. For a higher head, the
    inclusion acts pointwise on the tuple of argument tables. -/
def step : ∀ n b, Link (keys n b) (keys (n+1) b)
  | 0 => headMap (K := bottom) (J := table (keys 0)) (fun _ => Link.empty _)
  | n+1 => headMap (tableMap (step n))

end P15.Diagrams
