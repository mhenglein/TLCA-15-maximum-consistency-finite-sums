import P15.Witness

/-! Constructive unbounded search using a proof that some finite
    stage succeeds. The stopping proof is erased. -/
namespace P15.Searching
variable {W : Type}

def Step (f : Nat → Option W) (i j : Nat) := f j = none ∧ i = j + 1

theorem accessible (f : Nat → Option W) (k n : Nat) (h : f (n+k) ≠ none) :
    Acc (Step f) n := by
  induction k generalizing n with
  | zero => exact .intro n (fun _ p => False.elim (h p.1))
  | succ k ih =>
    refine .intro n ?_
    rintro _ ⟨_,rfl⟩
    exact ih (n+1) (by rwa [show n+1+k = n+k.succ by omega])

def loop (f : Nat → Option W) (n : Nat) (a : Acc (Step f) n) : W :=
  let State := {i // Acc (Step f) i}
  letI : WellFoundedRelation State := ⟨InvImage (Step f) Subtype.val,
    .intro (fun i => InvImage.accessible Subtype.val i.property)⟩
  let rec go (i : State) : W :=
    match e : f i.val with
    | some w => w
    | none => go ⟨i.val+1,i.property.inv (show Step f (i.val+1) i.val from ⟨e,rfl⟩)⟩
  termination_by i
  decreasing_by exact ⟨e,rfl⟩
  go ⟨n,a⟩

def first (f : Nat → Option W) (h : ∃ n, f n ≠ none) : W :=
  loop f 0 (by
    obtain ⟨n,p⟩ := h
    exact accessible f n 0 (by rwa [Nat.zero_add]))

/-! Search all empty/nonempty patterns with one common size n.
    The context and result determine the finite list of atoms. -/
open Transfer Support
variable {Γ : Cx} {A K : Ty} {M N : Assignment} {n : Nat}

def trial (n : Nat) (M : Assignment) : Assignment :=
  fun i => if M i = .zero then .zero else Many.size n

theorem ground (n : Nat) (M : Assignment) : GroundMap (trial n M) := by
  intro i
  unfold trial
  split
  · trivial
  · exact Many.model_ground n i

theorem section_size (k : K.ground) : ∃ n, Nonempty (Section K (Many.size n)) := by
  let l := (present K k).values
  let n := l.elems.length
  obtain ⟨p,h⟩ := Descent.gather (Y := fun _ => Fin n) l
    (fun x j => l.elems.get j = x) (fun x => List.mem_iff_get.mp (l.covers x))
  refine ⟨n,⟨Many.code n ∘ p,l.elems.get ∘ Many.index n,?_⟩⟩
  intro x
  rw [Function.comp_apply,Function.comp_apply,Many.index_code,h]

def adjust (a : Section K (Many.size n)) (g : Allowed (fun _ => K) M) (i : Nat) :
    Section (M i) (trial n M i) := by
  unfold trial
  by_cases e : M i = .zero
  · rw [if_pos e,e]
    exact ⟨id,id,fun _ => rfl⟩
  rw [if_neg e,(g i).resolve_right e]
  exact a

def compareRel (a : Section K (Many.size n)) (g : Allowed (fun _ => K) M) :
    Relations M (trial n M) := fun i x y => (adjust a g i).up x = y

theorem compare_trial (a : Section K (Many.size n)) (g : Allowed (fun _ => K) M)
    (s t : Tm Γ A) (h : ∀ N ∈ masks (Γ.flatMap names ++ names A),
      Agree emptyAtoms (s.inst (trial n N)) (t.inst (trial n N))) :
    Agree emptyAtoms (s.inst M) (t.inst M) := by
  let U := Γ.flatMap names ++ names A
  let B : Assignment := fun i => if M i = .zero then .zero else two
  have u : Allowed bits B := by
    intro i
    unfold B
    split
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨N,v,w⟩ := maskMatch u U
  apply transfer (compareRel a g) s t (fun i _ =>
    ⟨(adjust a g i).up,(adjust a g i).down,fun _ => rfl,fun x y e =>
      e ▸ (adjust a g i).back x⟩)
  apply transfer (agreeRel (trial n M) (trial n N)) s t _ (h N v)
  intro i r
  refine agreeLift i ?_
  unfold trial
  rw [← w i r]
  dsimp only [B]
  split <;> rfl

structure Result (s t : Tm Γ A) where
  size : Nat
  mask : Assignment
  certificate : Separator (trial size mask) s t

def check (s t : Tm Γ A) (n : Nat) : (xs : List Assignment) →
    Search (∀ M ∈ xs, Agree emptyAtoms (s.inst (trial n M)) (t.inst (trial n M))) (Result s t)
  | [] => .all (by intro _ h; cases h)
  | M :: ms =>
    match atModel (ground n M) s t with
    | .found w => .found ⟨n,M,w⟩
    | .all e =>
      match check s t n ms with
      | .found w => .found w
      | .all k => .all (List.forall_mem_cons.mpr ⟨e,k⟩)

def stage (s t : Tm Γ A) (n : Nat) : Option (Result s t) :=
  match check s t n (masks (Γ.flatMap names ++ names A)) with
  | .found w => some w
  | .all _ => none

theorem stage_failure (s t : Tm Γ A) (n : Nat) (e : stage s t n = none) :
    ∀ M ∈ masks (Γ.flatMap names ++ names A),
      Agree emptyAtoms (s.inst (trial n M)) (t.inst (trial n M)) := by
  unfold stage at e
  split at e
  · cases e
  · assumption

theorem success (s t : Tm Γ A) (ne : ¬ BetaEta s t) : ∃ n, stage s t n ≠ none := by
  obtain ⟨M,m,⟨w⟩⟩ := Witness.positive ne
  let U := Γ.flatMap names ++ names A
  obtain ⟨n,⟨a⟩⟩ := section_size (packGround m U)
  refine ⟨n,?_⟩
  intro h
  have u := compare_trial a (size m U) s t (stage_failure s t n h)
  have v := transfer (graph m U) s t (graphLift m U) u
  have eq := ground_complete (m.cx Γ) (m.ty A) _ _ v
  exact different true ((beta_subset true w.l).symm.trans
    ((Conv.plug w.hole eq).trans (beta_subset true w.r)))

/-- A total data-producing search for pairs known to be inequivalent.
    There is no input size or type-order bound. -/
def separator (s t : Tm Γ A) (ne : ¬ BetaEta s t) : Result s t :=
  first (stage s t) (success s t ne)

end P15.Searching
