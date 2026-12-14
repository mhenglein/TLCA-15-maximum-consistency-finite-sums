import P15.Simulation
import P15.Many

/-! One ground assignment for all diagrams of a fixed rank.
    The assignment also works for function results. The alphabet must
    therefore include the result type, even when the context is empty. -/
namespace P15.Diagrams
open Transfer SyntaxRel LongForms Tm
open Samples (height children root_mem)
variable {Γ : Cx} {A : Ty} {T : World} {n s k : Nat}

theorem coding {X : Type} (l : Listing X) :
    ∃ M : Assignment, GroundMap M ∧ Nonempty (V M Z) ∧ ∃ c : X → V M Z, Function.Injective c := by
  let m := l.elems.length + 1
  obtain ⟨p,hp⟩ := Descent.gather (Y := fun _ => Fin l.elems.length) l
    (fun x j => l.elems.get j = x) (fun x => List.mem_iff_get.mp (l.covers x))
  let a : X → Fin m := fun x => (p x).castSucc
  have inj : Function.Injective a := by
    intro x y h
    have g : p x = p y := Fin.ext (congrArg (@Fin.val m) h)
    exact (hp x).symm.trans ((congrArg l.elems.get g).trans (hp y))
  exact ⟨Many.model m,Many.model_ground m,⟨Many.code m ⟨0,Nat.succ_pos _⟩⟩,
    Many.code m ∘ a,(Many.code_inj _).comp inj⟩

theorem hasVar (h : A ∈ Γ) : Nonempty (Var Γ A) := by
  induction Γ with
  | nil => cases h
  | cons B Γ ih =>
    rcases List.mem_cons.mp h with rfl | w
    · exact ⟨.vz⟩
    obtain ⟨x⟩ := ih w
    exact ⟨.vs x⟩

theorem simple_child (a : Simple A) : ∀ B ∈ children A, Simple B := by
  induction a with
  | point | tag =>
    intro B h
    obtain rfl := List.mem_singleton.mp h
    constructor
  | arr a b i j =>
    intro B h
    rw [children] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .arr a b
    exact (List.mem_append.mp h).elim (i B) (j B)

def alphabet (Δ : Cx) : World :=
  ⟨{A // A ∈ Δ},⟨Δ.attach,List.mem_attach Δ,inferInstance⟩,Subtype.val⟩

def Allowed (T : World) (A : Ty) := ∀ X ∈ children A, Offers T X

theorem domains_of (h : Allowed T A) : Domains T A := by
  induction A with
  | arr A B _ j =>
    exact ⟨h A (List.mem_cons_of_mem _ (List.mem_append_left _ (root_mem A))),
      j (fun _ p => h _ (List.mem_cons_of_mem _ (List.mem_append_right _ p)))⟩
  | _ => trivial

theorem arity_height (A : Ty) : arity A ≤ height A := by
  induction A with
  | arr A B _ j => rw [arity,height]; omega
  | _ => exact Nat.le_refl _

theorem canTest (h : Allowed T A) (b : s+s+height A ≤ k+1) : CanTest T s k A := by
  induction A with
  | arr A B _ j =>
    rw [height] at b
    refine ⟨domains_of (fun _ p => h _ (List.mem_cons_of_mem _ (List.mem_append_left _ p))),
      ?_,j (fun _ p => h _ (List.mem_cons_of_mem _ (List.mem_append_right _ p))) (by omega)⟩
    have := arity_height A
    omega
  | _ => trivial

/-- Choose the types before seeing the diagram. For each diagram a single
    valuation distinguishes every two different reads within the cost bound. -/
theorem realize_bounded (cΓ : ∀ ⦃B⦄, Var Γ B → Simple B) (a : Simple A) (n r : Nat) :
    ∃ (M : Assignment) (_ : GroundMap M), ∀ b : Diagram (n+1) (namesOf Γ),
      ∃ v : Valuation (ctx M Γ), ∀ {p q : Tm Γ A}
        (i : Ranked (n+1) false p) (j : Ranked (n+1) false q),
        i.cost ≤ r → j.cost ≤ r → (p.inst M).eval v = (q.inst M).eval v →
        i.read (assignNames Γ) b = j.read (assignNames Γ) b := by
  let Δ := (A :: Γ).flatMap children
  let T := alphabet Δ
  have mem (B : Ty) (t : B ∈ A :: Γ) : B ∈ Δ :=
    List.mem_flatMap.mpr ⟨B,t,root_mem B⟩
  have allowed (B : Ty) (h : B ∈ Δ) : Allowed T B := by
    obtain ⟨C,t,z⟩ := List.mem_flatMap.mp h
    exact fun X p => ⟨⟨X,List.mem_flatMap.mpr ⟨C,t,Samples.children_sub C z X p⟩⟩,rfl⟩
  have small (B : Ty) (h : B ∈ Δ) : height B < Samples.bound Δ := by
    obtain ⟨v⟩ := hasVar h
    exact Samples.smaller v
  let s := Γ.length + r
  let k := s + s + Samples.bound Δ
  let U := Network.net (keys (n+1) two) T k
  have all : AllSimple U := by
    intro x
    have hx : U.ty x ∈ Δ := x.1.1.property
    obtain ⟨B,t,z⟩ := List.mem_flatMap.mp hx
    apply simple_child _ _ z
    rcases List.mem_cons.mp t with e | h
    · exact e.symm ▸ a
    obtain ⟨v⟩ := hasVar h
    exact cΓ v
  have test (x : U.Name) : CanTest T s k (U.ty x) := by
    have hx : U.ty x ∈ Δ := x.1.1.property
    exact canTest (allowed _ hx) (by have := small _ hx; unfold k; omega)
  obtain ⟨d,u⟩ := Network.universal (keys (n+1) two) T k
  obtain ⟨M,m,⟨v₀⟩,c,ci⟩ := coding ((keys (n+1) Z).list U)
  obtain ⟨e,g⟩ := model (s := s) m v₀ (c := c) ci u all test
  refine ⟨M,m,?_⟩
  intro b
  have types (B : Ty) (h : B ∈ Γ) : Offers T B :=
    ⟨⟨B,mem B (List.mem_cons_of_mem A h)⟩,rfl⟩
  obtain ⟨f,hf⟩ := u.start types (by dsimp [k,s]; omega) b
  have tracks {p : Tm Γ A} (i : Ranked (n+1) false p) (l : i.cost ≤ r) :
      Matches d c e A f (i.read (assignNames Γ) b) ((p.inst M).eval (actual e f)) := by
    rw [← hf]
    exact simulation g r i l (Nat.le_refl _) f
  refine ⟨actual e f,?_⟩
  intro p q i j l h eq
  have t := tracks i l
  rw [eq] at t
  have ha := mem A List.mem_cons_self
  have size : Γ.length + arity A ≤ k + 1 := by
    have := arity_height A
    have := small _ ha
    dsimp [k,s]
    omega
  exact Matches.unique ci u a (domains_of (allowed _ ha)) (names_small Γ) size t (tracks j h)

/-- There are only finitely many functions from diagrams to result tables.
    Taking one representative of each bounds the cost without bounding
    the size of the input terms. No choice over an infinite set is needed. -/
theorem representatives {S : World} {e : Env Γ S} (w : Naming e) (a : Simple A) (n : Nat) :
    ∃ r, ∀ {p : Tm Γ A} (i : Ranked n false p), ∃ (q : Tm Γ A) (j : Ranked n false q),
      j.cost ≤ r ∧ ∀ d, i.read e d = j.read e d := by
  let ds := ((keys n two).list S).arr Coordinates.bool
  let fs := ds.arr ((table (keys n) A).list S)
  have bound (xs : List (Diagram n S → (table (keys n) A).Obj S)) :
      ∃ r, ∀ f ∈ xs, ∃ p : Program Γ n A, p.2.cost ≤ r ∧ ∀ d, f d = run e p d := by
    induction xs with
    | nil => exact ⟨0,by intro f h; cases h⟩
    | cons f xs ih =>
      obtain ⟨r,h⟩ := ih
      obtain ⟨p,v⟩ := represent w.onto w.simple a f
      refine ⟨max r p.2.cost,?_⟩
      intro g t
      rcases List.mem_cons.mp t with rfl | t
      · exact ⟨p,Nat.le_max_right _ _,fun d => (v d).symm⟩
      obtain ⟨q,l,k⟩ := h g t
      exact ⟨q,Nat.le_trans l (Nat.le_max_left _ _),k⟩
  obtain ⟨r,h⟩ := bound fs.elems
  refine ⟨r,?_⟩
  intro p i
  obtain ⟨⟨q,j⟩,l,k⟩ := h (i.read e) (fs.covers _)
  exact ⟨q,j,l,k⟩

/-- One ground assignment per simple judgment and rank. The valuation
    depends on the diagram, never on the two terms or their sizes. -/
theorem realize_rank (cΓ : ∀ ⦃B⦄, Var Γ B → Simple B) (a : Simple A) (n : Nat) :
    ∃ (M : Assignment) (_ : GroundMap M), ∀ b : Diagram n (namesOf Γ),
      ∃ v : Valuation (ctx M Γ), ∀ {p q : Tm Γ A}
        (i : Ranked n false p) (j : Ranked n false q),
        (p.inst M).eval v = (q.inst M).eval v →
        i.read (assignNames Γ) b = j.read (assignNames Γ) b := by
  have names := naming cΓ
  obtain ⟨r,short⟩ := representatives names a n
  obtain ⟨M,m,w⟩ := realize_bounded cΓ a n r
  refine ⟨M,m,?_⟩
  intro b
  obtain ⟨d,g⟩ := extend_bits ((keys n two).list _) ((keys (n+1) two).list _)
    ((step n two).app _) ((step n two).inj _) b
  obtain ⟨v,h⟩ := w d
  have lift {p : Tm Γ A} (i : Ranked n false p) :
      (tableMap (step n) A).app _ (i.read (assignNames Γ) b) =
        i.raise.read (assignNames Γ) d := by
    rw [← g]
    exact i.read_raise _ d
  refine ⟨v,?_⟩
  intro p q i j eq
  obtain ⟨_,x,l,t⟩ := short i
  obtain ⟨_,y,k,u⟩ := short j
  have ex := eta_finite (reflect_all names i x t) M m v
  have ey := eta_finite (reflect_all names j y u) M m v
  rw [t b,u b]
  apply (tableMap (step n) A).inj _
  rw [lift,lift]
  exact h x.raise y.raise (by rwa [Ranked.raise_cost]) (by rwa [Ranked.raise_cost])
    (ex.symm.trans (eq.trans ey))

/-- A fixed rank suffices to bound the model, even at an arrow result. -/
theorem bounded_complete (cΓ : ∀ ⦃B⦄, Var Γ B → Simple B) (a : Simple A) (n : Nat) :
    ∃ (M : Assignment) (_ : GroundMap M), ∀ {p q : Tm Γ A}
      (_ : Ranked n false p) (_ : Ranked n false q),
      Agree emptyAtoms (p.inst M) (q.inst M) → BetaEta p q := by
  obtain ⟨M,m,w⟩ := realize_rank cΓ a n
  refine ⟨M,m,?_⟩
  intro p q i j eq
  apply reflect_all (naming cΓ) i j
  intro b
  obtain ⟨v,k⟩ := w b
  exact k i j (eq v)

variable {p q : Tm Γ A}

theorem reads_iff (cΓ : ∀ ⦃B⦄, Var Γ B → Simple B)
    (i : Ranked n false p) (j : Ranked n false q) :
    i.read (assignNames Γ) = j.read (assignNames Γ) ↔ BetaEta p q := by
  refine ⟨fun h => reflect_all (naming cΓ) i j (congrFun h),?_⟩
  intro eq
  obtain ⟨M,m,w⟩ := realize_rank cΓ i.simple n
  funext b
  obtain ⟨v,k⟩ := w b
  exact k i j (eta_finite eq M m v)

/-- Decide equality given ranked syntax. No finite model is constructed
    at runtime. Only the two functions on diagrams are compared. -/
def decideRanked (cΓ : ∀ ⦃B⦄, Var Γ B → Simple B)
    (i : Ranked n false p) (j : Ranked n false q) : Decidable (BetaEta p q) :=
  -- Repeated keys would multiply the number of diagrams exponentially.
  let ks := (keys n two).list (namesOf Γ)
  letI := ks.eq
  let unique : Listing (Key n (namesOf Γ)) :=
    ⟨ks.elems.eraseDups,fun x => List.mem_eraseDups.mpr (ks.covers x),ks.eq⟩
  let ds := unique.arr Coordinates.bool
  let ts := (table (keys n) A).list (namesOf Γ)
  letI : Decidable (i.read (assignNames Γ) = j.read (assignNames Γ)) := ds.funEq ts _ _
  decidable_of_iff _ (reads_iff cΓ i j)

end P15.Diagrams
