import P15.Calls

/-! Cancellation of a fresh predicate on long forms. We use one
    induction on each tree. Head variables are allowed to occur in
    arguments and tests, including the test that restricts the equation. -/
namespace P15.Tracking
open Tm LongForms SyntaxRel
variable {Γ : Cx} {A B : Ty} {i : Nat} {p : Tm Γ two}

abbrev Property := ∀ ⦃Γ A⦄, Tm Γ A → Prop

def Args.all (P : Property) : {A : Ty} → Args Γ i A → Prop
  | _, .done => True
  | _, .more x a => P x ∧ a.all P

abbrev IsLong : Property := fun _ _ s => Long s

def Solves : Property := fun {Γ A} s =>
  ∀ ⦃t : Tm Γ A⦄, Long t → ∀ ⦃p : Tm Γ two⦄, Seen p s t → Along p s t

def Spans (P : Property) : Property := fun {Γ A} s =>
  ∀ ⦃i⦄ (a : Args Γ i A), a.all P →
    ∃ (B : Ty) (f : Var Γ B) (b : Args Γ i B), b.all P ∧ a.call s = b.call (var f)

variable {P : Property} {s t : Tm Γ A}

theorem Spans.start (x : Var Γ A) : Spans P (var x) :=
  fun _ a h => ⟨_,x,a,h,rfl⟩

theorem Spans.step {f : Tm Γ (.arr A B)} (u : Spans P f) (v : P s) :
    Spans P (app f s) := fun _ a h => u (.more s a) ⟨v,h⟩

theorem spans_long (h : Head s) : Spans IsLong s := by
  suffices ∀ {b : Bool} {Γ A} {t : Tm Γ A}, Form b t →
      (if b then Spans IsLong t else Long t) from this h
  intro b Γ A t ht
  induction ht with
  | head x _ => exact .start x
  | arg _ _ i j => exact Spans.step i j
  | point h _ => exact Form.point h
  | yes => exact Form.yes
  | no => exact Form.no
  | test a p l r _ _ _ => exact Form.test a p l r
  | abs a h _ => exact Form.abs a h

theorem Reads.solve {a b : Args Γ i A} (h : Reads p a b)
    (e : a.all Solves) (d : b.all IsLong) (q : Along p s t) :
    Along p (a.call s) (b.call t) := by
  induction a with
  | done =>
    cases b
    exact q
  | more x a j =>
    cases b with
    | more y b => exact j h.tail e.2 d.2 (q.app (e.1 d.1 h.input))

theorem solve_head {s t : Tm Γ (.atom i)} (u : Spans Solves s) (v : Head t)
    (h : Seen p s t) : Along p s t := by
  obtain ⟨A,f,a,e,rfl⟩ : ∃ (A : Ty) (f : Var Γ A) (a : Args Γ i A),
      a.all Solves ∧ s = a.call (var f) := u .done True.intro
  obtain ⟨B,g,b,d,rfl⟩ : ∃ (B : Ty) (g : Var Γ B) (b : Args Γ i B),
      b.all IsLong ∧ t = b.call (var g) := spans_long v .done True.intro
  by_cases j : index f = index g
  · obtain ⟨rfl,rfl⟩ := index_inj f g j
    exact (h.reads a b f).solve e d (.refl _)
  · exact (h.head a b f g j).impossible _ _

theorem solve_point {s : Tm Γ Z} (u : Spans Solves s) : Solves s := by
  intro t v
  suffices ∀ {b : Bool} {Δ A} {t : Tm Δ A}, Form b t → b = false →
      ∀ h : A = Z, ∀ x : Tm Δ Z, Spans Solves x → ∀ q : Tm Δ two,
        Seen q x (h ▸ t) → Along q x (h ▸ t) from fun _ e => this v rfl rfl s u _ e
  intro b Δ A a ha
  induction ha with
  | head | arg => intro h; contradiction
  | point v _ =>
    intro _ _ x k q e
    exact solve_head k v e
  | yes | no | abs => intro _ h; contradiction
  | test _ _ _ _ _ l r =>
    rintro _ h x k q e
    subst h
    exact (Along.join (l rfl rfl x k _ e.symm.left.symm).symm
      (r rfl rfl x k _ e.symm.right.symm).symm).symm

theorem solve_abs {s : Tm (A :: Γ) B} (h : Solves s) : Solves s.lam := by
  intro t d p e
  cases d with
  | abs _ a => exact (h a e.body).abs
  | test w => rcases w with g | g <;> contradiction

theorem solves (s : Tm Γ A) (h : Long s) : Solves s := by
  suffices ∀ {b : Bool} {Δ B} {t : Tm Δ B}, Form b t →
      (if b then Spans Solves t else Solves t) from this h
  intro b Δ B t ht
  induction ht with
  | head x _ => exact Spans.start x
  | arg _ _ i j => exact Spans.step i j
  | point _ i => exact solve_point i
  | yes | no => exact fun _ _ _ e => e.bool
  | test _ _ _ _ _ l r =>
    intro u a q d
    exact Along.join (l a d.left) (r a d.right)
  | abs _ _ i => exact solve_abs i

theorem cancel (a : Long s) (b : Long t)
    (h : BetaEta (app (var .vz) (s.wk (B := .arr A two))) (app (var .vz) t.wk)) :
    BetaEta s t :=
  (solves s a b (p := yes) (Seen.fresh (.of h))).finish

theorem simple_cancel (c : ∀ ⦃B⦄, Var Γ B → Simple B) (a : Simple A)
    (h : BetaEta (app (var .vz) (s.wk (B := .arr A two))) (app (var .vz) t.wk)) :
    BetaEta s t := by
  obtain ⟨x,i,u⟩ := normalize s c a
  obtain ⟨y,j,v⟩ := normalize t c a
  have e : Seen yes s t := Seen.fresh (.of h)
  exact u.trans ((solves x i j (e.change u.symm v.symm)).finish.trans v.symm)

end P15.Tracking
