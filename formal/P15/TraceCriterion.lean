import P15.FullRows

/-! Existence of a trace exactly describes path feasibility. The
    missing direction for maximum starts from a syntactic path for
    which there is no refutation, not from a given valuation. -/
namespace P15.Samples
open Tm Transfer SyntaxRel LongForms Tracking
variable {Γ P : Cx} {M : Assignment} {A : Ty}

def Reflects (m : GroundMap M) (e : Store P M) (ρ : Ren Γ P) (t : Tm Γ A) : Bool → Prop
  | true => ∀ r ∈ graph m e A ((t.inst M).eval (pull e ρ)), Trace (graphs m e) ρ t (.row r)
  | false => ∀ i : Tuple P A, Trace (graphs m e) ρ t
      (.test (i, read e A ((t.inst M).eval (pull e ρ)) i))

theorem complete {b : Bool} {t : Tm Γ A} (h : Form b t)
    (m : GroundMap M) (e : Store P M) (ρ : Ren Γ P) : Reflects m e ρ t b := by
  induction h with
  | head x =>
    intro r w
    simp only [Tm.inst,Tm.eval,pull_name] at w
    exact .name x r w
  | @arg Γ A B f x _ _ i j =>
    intro r w
    let v := (x.inst M).eval (pull e ρ)
    have d : (tests e A v,r) ∈ graph m e (.arr A B) ((f.inst M).eval (pull e ρ)) :=
      graph_mem.mpr ⟨v,r,w,rfl⟩
    apply Trace.apply (i ρ _ d)
    intro k a
    obtain ⟨xs,_,rfl⟩ := List.mem_map.mp a
    exact j ρ xs
  | point _ i => exact fun _ => .point (i ρ _ List.mem_cons_self)
  | yes => exact fun _ => .yes
  | no => exact fun _ => .no
  | @test Γ A p s t _ _ _ _ i j k =>
    intro xs
    have c : Trace (graphs m e) ρ p (.test ((),(p.inst M).eval (pull e ρ))) :=
      .bit (i ρ _ List.mem_cons_self)
    rw [Probes.eval_if]
    cases a : (p.inst M).eval (pull e ρ) with
    | inl u =>
      erw [a] at c
      exact .left c (j ρ xs)
    | inr u =>
      erw [a] at c
      exact .right c (k ρ xs)
  | abs _ _ i =>
    rintro ⟨x,xs⟩
    exact .abs x (i (push ρ x) xs)

theorem trace_of_model {p : Tm Γ two} (h : Long p) (m : GroundMap M)
    (g : Valuation (ctx M Γ)) (a : (p.inst M).eval g = Sum.inl ()) : accepts p := by
  let e := values (bank m Γ)
  obtain ⟨ρ,rfl⟩ := assign e g (by
    intro T t y
    exact named ((bank_mem (m := m) (Γ := Γ) (v := y)).mpr
      (List.mem_flatMap.mpr ⟨_,t,root_mem T⟩)))
  have b := complete h m e ρ ()
  rw [a] at b
  exact ⟨_,M,m,e,graphs m e,ρ,fun _ x => consistent m (full m Γ x) (e x),b⟩

theorem infeasible {p : Tm Γ two} (h : Long p) : FiniteEq p no ↔ ¬ accepts p := by
  constructor
  · exact fun g w => not_finite w g
  · intro u M m g
    cases a : (p.inst M).eval g with
    | inl v => exact False.elim (u (trace_of_model h m g a))
    | inr v => rfl

theorem path_long {p : Tm Γ two} (h : Path p) : Long p := by
  induction h with
  | start => exact .yes
  | left d _ i => exact .test (.inr rfl) d i .no
  | right d _ i => exact .test (.inr rfl) d .no i

def TraceReflection : Prop :=
  ∀ ⦃Γ⦄ ⦃p : Tm Γ two⦄, (∀ ⦃A⦄, Var Γ A → Simple A) →
    Tm Γ Z → Path p → (¬ accepts p) → BetaEta p no

theorem fixed_iff_traces : FixedReflection ↔ TraceReflection := by
  rw [fixed_iff_paths]
  constructor
  · exact fun h _ _ c z p k => h c z p ((infeasible (path_long p)).mpr k)
  · exact fun h _ _ c z p k => h c z p ((infeasible (path_long p)).mp k)

theorem maximum_iff_traces : Maximum BetaEta ↔ TraceReflection :=
  Tracking.maximum_iff_fixed.trans fixed_iff_traces

end P15.Samples
