import P15.Enumeration

/-! The intersection step for tables on diagram extensions.
    State and output types may depend on the face. The hypotheses
    concern individual states and individual outputs, not tables. -/
namespace P15.Descent

structure Frame where
  State : Type
  Out : State → Type

abbrev Table (D : Frame) := ∀ d, D.Out d

structure Edge (L U : Frame) where
  cut : U.State → L.State
  onto : ∀ l, ∃ u, cut u = l
  up : ∀ u, L.Out (cut u) → U.Out u
  inj : ∀ u x y, up u x = up u y → x = y

variable {I L R U : Frame}

def Edge.lift (a : Edge L U) (t : Table L) : Table U :=
  fun u => a.up u (t (a.cut u))

theorem Edge.injective (a : Edge L U) (t v : Table L) (h : a.lift t = a.lift v) : t = v := by
  funext l
  obtain ⟨u,rfl⟩ := a.onto l
  exact a.inj u _ _ (congrFun h u)

/-- The value x at i induces the designated value at l. -/
def Gives (a : Edge I L) {i : I.State} (x : I.Out i) {l : L.State}
    (h : a.cut l = i) (y : L.Out l) := a.up l (h.symm ▸ x) = y

theorem unique (a : Edge I L) {i : I.State} {x y : I.Out i} {l : L.State}
    {h : a.cut l = i} {z : L.Out l} (u : Gives a x h z) (v : Gives a y h z) : x = y := by
  subst i
  exact a.inj l _ _ (u.trans v.symm)

/-- Every compatible pair of extensions can be joined. -/
def Join (a : Edge I L) (b : Edge I R) (c : Edge L U) (d : Edge R U) :=
  ∀ l r, a.cut l = b.cut r → ∃ u, c.cut u = l ∧ d.cut u = r

/-- Whenever two outputs coincide upstairs, both are induced by
    one output at the common state. -/
def Intersect (a : Edge I L) (b : Edge I R) (c : Edge L U) (d : Edge R U) :=
  ∀ u i (h : a.cut (c.cut u) = i) (k : b.cut (d.cut u) = i)
    (x : L.Out (c.cut u)) (y : R.Out (d.cut u)), c.up u x = d.up u y →
    ∃ z : I.Out i, Gives a z h x ∧ Gives b z k y

variable {a : Edge I L} {b : Edge I R} {c : Edge L U} {d : Edge R U}
variable {s : Table L} {t : Table R}

theorem pair (j : Join a b c d) (p : Intersect a b c d) (e : c.lift s = d.lift t)
    {i : I.State} {l : L.State} {r : R.State} (h : a.cut l = i) (k : b.cut r = i) :
    ∃ z : I.Out i, Gives a z h (s l) ∧ Gives b z k (t r) := by
  obtain ⟨u,rfl,rfl⟩ := j l r (h.trans k.symm)
  exact p u i h k _ _ (congrFun e u)

theorem common (j : Join a b c d) (p : Intersect a b c d) (e : c.lift s = d.lift t)
    (i : I.State) : ∃ z : I.Out i,
    (∀ l (h : a.cut l = i), Gives a z h (s l)) ∧
    (∀ r (h : b.cut r = i), Gives b z h (t r)) := by
  obtain ⟨l,h⟩ := a.onto i
  obtain ⟨r,k⟩ := b.onto i
  obtain ⟨z,x,y⟩ := pair j p e h k
  refine ⟨z,?_,?_⟩
  · intro l' h'
    obtain ⟨w,x',y'⟩ := pair j p e h' k
    exact (unique b y' y) ▸ x'
  · intro r' k'
    obtain ⟨w,x',y'⟩ := pair j p e h k'
    exact (unique a x' x) ▸ y'

theorem gather {X : Type} {Y : X → Type} (f : Listing X) (q : ∀ i, Y i → Prop)
    (h : ∀ i, ∃ y, q i y) : ∃ v : ∀ i, Y i, ∀ i, q i (v i) := by
  letI := f.eq
  have step (xs : List X) :
      ∃ v : ∀ i, i ∈ xs → Y i, ∀ i (u : i ∈ xs), q i (v i u) := by
    induction xs with
    | nil => exact ⟨fun _ u => False.elim (List.not_mem_nil u),fun _ u => by cases u⟩
    | cons x xs j =>
      obtain ⟨v,w⟩ := j
      obtain ⟨y,k⟩ := h x
      refine ⟨fun i u => if d : i = x then d.symm ▸ y else v i ((List.mem_cons.mp u).resolve_left d),?_⟩
      intro i u
      dsimp only
      split
      · subst i; exact k
      · exact w i _
  obtain ⟨v,w⟩ := step f.elems
  exact ⟨fun i => v i (f.covers i),fun i => w i _⟩

theorem tables (f : Listing I.State) (j : Join a b c d) (p : Intersect a b c d)
    (e : c.lift s = d.lift t) : ∃ w : Table I, a.lift w = s ∧ b.lift w = t := by
  obtain ⟨w,k⟩ := gather f (Y := I.Out) (fun i z =>
    (∀ l (h : a.cut l = i), Gives a z h (s l)) ∧
    (∀ r (h : b.cut r = i), Gives b z h (t r))) (common j p e)
  exact ⟨w,funext (fun l => (k _).1 l rfl),funext (fun r => (k _).2 r rfl)⟩

end P15.Descent
