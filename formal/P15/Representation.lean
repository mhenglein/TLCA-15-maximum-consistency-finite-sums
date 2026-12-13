import P15.Ranked

/-! Uniform representation. Each structural key is represented by
    a single head application, independently of the assignment of
    bits. Every assignment of one table per diagram is represented
    by a single long term in a simple world containing all names. -/
namespace P15.Diagrams
open Tm SyntaxRel LongForms
variable {Γ : Cx} {S : World} {A C : Ty} {n : Nat} {e : Env Γ S}

def AllSimple (S : World) := ∀ x, Simple (S.ty x)
def Onto (e : Env Γ S) := ∀ ⦃A⦄ (x : Typed S A), ∃ v : Var Γ A, e v = x

theorem Onto.push (o : Onto e) (A : Ty) : Onto (e.push A) := by
  rintro B ⟨x|x,h⟩
  · obtain ⟨v,k⟩ := o (A := B) ⟨x,h⟩
    exact ⟨.vs v,congrArg ((named B).up (old S (oneName A))) k⟩
  · change A = B at h
    subst B
    exact ⟨.vz,rfl⟩

theorem AllSimple.add (p : AllSimple S) (a : Simple A) : AllSimple (S.add (oneName A)) := by
  rintro (x|_)
  · exact p x
  · exact a

abbrev Program (Γ : Cx) (n : Nat) (A : Ty) := Σ s : Tm Γ A, Ranked n false s

def run (e : Env Γ S) (p : Program Γ n A) (d : Diagram n S) : (table (keys n) A).Obj S :=
  p.2.read e d

def Represents (n : Nat) (e : Env Γ S) (A : Ty) :=
  ∀ f : Diagram n S → (table (keys n) A).Obj S, ∃ p : Program Γ n A, ∀ d, run e p d = f d

def Uniform (n : Nat) (e : Env Γ S) :=
  ∀ C, C = Z ∨ C = two → ∀ (t : Tail n S C C) (k : (keys n C).Obj S),
    ∃ (s : Tm Γ C) (a : Ranked n true s), ∀ d, a.read e d C t = k

theorem complete_head (o : Onto e) (p : AllSimple S)
    (h : ∀ A, Simple A → ∀ x : (prior n A).Obj S,
      ∀ (B : Ty) (f : Tm Γ (.arr A B)) (i : Ranked n true f),
        ∃ (g : Tm Γ B) (j : Ranked n true g),
          ∀ (d : Diagram n S) (C : Ty) (t : Tail n S C B),
            j.read e d C t = i.read e d C (x,t)) : Uniform n e := by
  intro C base t k
  have fill (A : Ty) (a : Simple A) (s : Tm Γ A) (i : Ranked n true s) (u : Tail n S C A)
      (r : ∀ d, i.read e d C u = k) :
      ∃ (w : Tm Γ C) (j : Ranked n true w), ∀ d, j.read e d C t = k := by
    induction a with
    | point =>
      rcases base with q|q <;> subst C
      · exact ⟨s,i,r⟩
      · cases u
    | tag =>
      rcases base with q|q <;> subst C
      · cases u
      · exact ⟨s,i,r⟩
    | @arr A B a _ _ ih =>
      obtain ⟨w,j,v⟩ := h A a u.1 B s i
      exact ih w j u.2 (fun d => (v d C u.2).trans (r d))
  cases n with
  | zero =>
    obtain ⟨A,x,u⟩ := k
    obtain ⟨v,g⟩ := o x
    have a : Simple A := x.property ▸ p x.val
    exact fill A a (var v) (.head v a) u (fun _ => by rw [Ranked.read,g]; rfl)
  | succ m =>
    obtain ⟨A,x,u⟩ := k
    obtain ⟨v,g⟩ := o x
    have a : Simple A := x.property ▸ p x.val
    exact fill A a (var v) (.head v a) u (fun _ => by rw [Ranked.read,g]; rfl)

theorem switch (w : Uniform n e) (b : A = Z ∨ A = two)
    (k : Key n S) (x y : Program Γ n A) :
    ∃ z : Program Γ n A, ∀ d : Diagram n S,
      run e z d = if d k then run e x d else run e y d := by
  obtain ⟨u,i,h⟩ := w two (.inr rfl) () k
  refine ⟨⟨_,.test b i x.2 y.2⟩,?_⟩
  intro d
  exact congrArg (fun b => if d b then run e x d else run e y d) (h d)

theorem patch (w : Uniform n e) (b : A = Z ∨ A = two)
    (x y : Program Γ n A) (t : Diagram n S) :
    ∃ z : Program Γ n A, run e z t = run e x t ∧
      ∀ d : Diagram n S, d ≠ t → run e z d = run e y d := by
  have build (ks : List (Key n S)) :
      ∃ z : Program Γ n A, run e z t = run e x t ∧
        ∀ d : Diagram n S, ∀ k ∈ ks, d k ≠ t k → run e z d = run e y d := by
    induction ks with
    | nil => exact ⟨x,rfl,by intro _ _ h; cases h⟩
    | cons k ks ih =>
      obtain ⟨u,g,h⟩ := ih
      cases p : t k with
      | true =>
        obtain ⟨z,r⟩ := switch w b k u y
        refine ⟨z,by rw [r,p,if_pos rfl,g],?_⟩
        intro d l a m
        rw [r]
        split
        next q =>
          rcases List.mem_cons.mp a with rfl|a
          · exact False.elim (m (q.trans p.symm))
          · exact h d l a m
        · rfl
      | false =>
        obtain ⟨z,r⟩ := switch w b k y u
        refine ⟨z,by rw [r,p,if_neg (by decide),g],?_⟩
        intro d l a m
        rw [r]
        split
        · rfl
        next q =>
          rcases List.mem_cons.mp a with rfl|a
          · exact False.elim (m ((Bool.eq_false_iff.mpr q).trans p.symm))
          · exact h d l a m
  let l := (keys n two).list S
  obtain ⟨z,g,h⟩ := build l.elems
  refine ⟨z,g,?_⟩
  intro d a
  obtain ⟨k,u⟩ := differ l Coordinates.bool d t a
  exact h d k (l.covers k) u

theorem represent_base (u : Uniform n e) (b : A = Z ∨ A = two) : Represents n e A := by
  intro f
  have at_one (d : Diagram n S) : ∃ x : Program Γ n A, run e x d = f d := by
    rcases b with rfl|rfl
    · obtain ⟨s,i,h⟩ := u Z (.inl rfl) () (f d)
      exact ⟨⟨s,.point i⟩,h d⟩
    · cases h : (f d : Bool) with
      | true => exact ⟨⟨_,.yes⟩,rfl⟩
      | false => exact ⟨⟨_,.no⟩,rfl⟩
  let l := ((keys n two).list S).arr Coordinates.bool
  letI := l.eq
  have loop (ds : List (Diagram n S)) :
      ∃ x : Program Γ n A, ∀ d ∈ ds, run e x d = f d := by
    induction ds with
    | nil =>
      obtain ⟨x,_⟩ := at_one (fun _ => false)
      exact ⟨x,by intro _ m; cases m⟩
    | cons d ds ih =>
      obtain ⟨x,r⟩ := at_one d
      obtain ⟨y,g⟩ := ih
      obtain ⟨z,p,q⟩ := patch u b x y d
      refine ⟨z,?_⟩
      intro d' v
      by_cases a : d' = d
      · subst d'; exact p.trans r
      · exact (q d' a).trans (g d' ((List.mem_cons.mp v).resolve_left a))
  obtain ⟨x,r⟩ := loop l.elems
  exact ⟨x,fun d => r d (l.covers d)⟩

def AllKeys (n : Nat) := ∀ {S : World} {Γ : Cx} {e : Env Γ S},
    Onto e → AllSimple S → Uniform n e

theorem represent_of_keys (u : AllKeys n) (o : Onto e) (p : AllSimple S)
    (a : Simple A) : Represents n e A := by
  induction a generalizing S Γ with
  | point => exact represent_base (u o p) (.inl rfl)
  | tag => exact represent_base (u o p) (.inr rfl)
  | @arr A B t _ _ ih =>
    intro f
    let X := oneName A
    let F := keys n two
    let g := fun d : Diagram n (S.add X) => f (d ∘ F.up (old S X)) (free F S X d)
    obtain ⟨⟨s,i⟩,h⟩ := ih (o.push A) (p.add t) g
    refine ⟨⟨s.lam,.abs t i⟩,?_⟩
    intro d
    funext v
    have k := h (attach F S X d v)
    dsimp only [g] at k
    have first : attach F S X d v ∘ F.up (old S X) = d := funext (attach_old F S X d v)
    have second : free F S X (attach F S X d v) = v := funext (attach_new F S X d v)
    rw [first,second] at k
    exact k

theorem uniform (n : Nat) : AllKeys n := by
  induction n with
  | zero =>
    intro S Γ e o p
    apply complete_head o p
    intro _ _ x
    cases x
  | succ n ih =>
    intro S Γ e o p
    apply complete_head o p
    intro A a x B f i
    obtain ⟨⟨s,j⟩,r⟩ := represent_of_keys ih o p a (fun _ => x)
    refine ⟨f.app s,.arg i j,?_⟩
    intro d C t
    have h : j.read e (cut d) = x := r (cut d)
    rw [Ranked.read,h]

theorem represent (o : Onto e) (p : AllSimple S) (a : Simple A) : Represents n e A :=
  represent_of_keys (uniform n) o p a

end P15.Diagrams
