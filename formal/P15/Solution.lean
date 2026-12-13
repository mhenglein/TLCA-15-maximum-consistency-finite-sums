import P15.Simulation
import P15.Many

/-! Realize every positive Boolean read in a finite model, including
    rank zero. The type alphabet is closed under arrow subexpressions.
    A single top rank suffices throughout the simulation. -/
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

theorem realize_top {p : Tm Γ two} (cΓ : ∀ ⦃A⦄, Var Γ A → Simple A)
    (i : Ranked (n+1) false p) (b : Diagram (n+1) (namesOf Γ))
    (h : i.read (assignNames Γ) b = true) : Samples.accepts p := by
  let Δ := Γ.flatMap children
  let T := alphabet Δ
  have types (A : Ty) (g : A ∈ Γ) : Offers T A :=
    ⟨⟨A,List.mem_flatMap.mpr ⟨A,g,root_mem A⟩⟩,rfl⟩
  let s := Γ.length + i.cost
  let k := s + s + Samples.bound Δ
  let U := Network.net (keys (n+1) two) T k
  have a : AllSimple U := by
    intro x
    have hx : U.ty x ∈ Δ := x.1.1.property
    obtain ⟨A,t,r⟩ := List.mem_flatMap.mp hx
    obtain ⟨v⟩ := hasVar t
    exact simple_child (cΓ v) _ r
  have w (x : U.Name) : CanTest T s k (U.ty x) := by
    have hx : U.ty x ∈ Δ := x.1.1.property
    apply canTest
    · intro B p
      obtain ⟨A,t,r⟩ := List.mem_flatMap.mp hx
      exact ⟨⟨B,List.mem_flatMap.mpr ⟨A,t,Samples.children_sub A r B p⟩⟩,rfl⟩
    obtain ⟨v⟩ := hasVar hx
    have := Samples.smaller v
    unfold k
    omega
  obtain ⟨d,u⟩ := Network.universal (keys (n+1) two) T k
  obtain ⟨f,hf⟩ := u.start types (by dsimp [k,s]; omega) b
  obtain ⟨M,m,⟨v₀⟩,c,ci⟩ := coding ((keys (n+1) Z).list U)
  obtain ⟨e,g⟩ := model (s := s) m v₀ (c := c) ci u a w
  have y := simulation g i.cost i (Nat.le_refl _) (Nat.le_refl _) f
  apply Samples.trace_of_model i.form m (actual e f)
  change (p.inst M).eval (actual e f) =
    bitVal M (i.read (assignNames Γ) (d ∘ (keys (n+1) two).up f)) at y
  rw [hf,h] at y
  exact y

theorem realize {p : Tm Γ two} (cΓ : ∀ ⦃A⦄, Var Γ A → Simple A)
    (i : Ranked n false p) (b : Diagram n (namesOf Γ))
    (h : i.read (assignNames Γ) b = true) : Samples.accepts p := by
  obtain ⟨d,g⟩ := extend_bits ((keys n two).list _) ((keys (n+1) two).list _)
    ((step n two).app _) ((step n two).inj _) b
  apply realize_top cΓ i.raise d
  have t : i.read (assignNames Γ) (cut d) = i.raise.read (assignNames Γ) d :=
    i.read_raise (assignNames Γ) d
  rw [← t,cut,g,h]

theorem diagramAcceptance : DiagramAcceptance :=
  fun {_ _} c _ _ {_} i b => realize c i b

theorem fixedReflection : Transfer.FixedReflection := fixed_of_diagrams diagramAcceptance

theorem fullMaximum : Maximum BetaEta := maximum_of_diagrams diagramAcceptance

end P15.Diagrams
