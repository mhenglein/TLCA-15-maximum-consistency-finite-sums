import P15.Solution

/-! An explicit alternative proved in Prop. A finite observation
    can already settle the original question while a smaller equation
    is being tested. No elimination of a double negation is needed. -/
namespace P15.Witness
open Tm Diagrams SyntaxRel Guarded LongForms
variable {Γ Δ : Cx} {A B : Ty} {P : Prop} {s t : Tm Γ A}

/-- Each individual ground instance can give the desired conclusion P
    in place of an equation. -/
def Ready (P : Prop) : Rel := fun {_ _} s t =>
  ∀ M, GroundMap M → BetaEta (s.inst M) (t.inst M) ∨ P

theorem under (h : BetaEta s t) : Ready P s t :=
  fun M _ => .inl (ambiguous true M h)

theorem rules (P : Prop) : Theory (Ready P) where
  contains := fun _ _ _ _ h => under (beta_subset true h)
  symm := fun _ _ _ _ h M m => (h M m).imp Conv.symm id
  trans := by
    intro Γ A s t u h j M m
    rcases h M m with a | p
    · exact (j M m).imp a.trans id
    · exact .inr p
  plug := by
    intro Γ A Δ B c s t h M m
    rw [Hole.inst_plug,Hole.inst_plug]
    exact (h M m).imp (Conv.plug (c.inst M)) id
  wk := by
    intro Γ A B s t h M m
    rw [inst_wk,inst_wk]
    exact (h M m).imp (fun a => (theory true).wk a) id

theorem reindex (N : Assignment) : Included (Ready P)
    (fun {_ _} s t => Ready P (s.inst N) (t.inst N)) := by
  intro Γ A s t h M m
  have back {Γ Δ : Cx} {A B : Ty} {s t : Tm Γ A} {x y : Tm Δ B}
      (c : Γ = Δ) (a : A = B) (i : HEq s x) (j : HEq t y) :
      BetaEta x y → BetaEta s t := by
    subst Δ B
    rw [eq_of_heq i,eq_of_heq j]
    exact id
  exact (h (thenMap N M) (fun i => m.ty (N i))).imp
    (back (twice_ctx N M Γ) (A.twice N M) (s.twice N M) (t.twice N M)) id

theorem flip_back (b : Tm Γ two) (h : BetaEta (iteTm b no yes) no) : BetaEta b yes := by
  let x : Tm [two] two := var .vz
  have eq : BetaEta (iteTm (iteTm x no yes) no yes) x := by
    apply ground_complete (by simp [GroundCtx,two,Ty.ground]) (by exact ⟨trivial,trivial⟩)
    intro g
    simp only [x,iteTm,eval,eval_wk,no,yes]
    cases g .vz <;> rfl
  have k := betaEta_sub eq (Sub.cons b .nil)
  simp only [x,ite_sub,sub,Sub.cons,no,yes] at k
  exact k.symm.trans ((iteScrut _ _ h).trans (iteRight _ _ _))

theorem boolean (c : ∀ ⦃B⦄, Var Γ B → Simple B) (b : Tm Γ two)
    (h : Ready P b yes) : BetaEta b yes ∨ P := by
  obtain ⟨p,l,e⟩ := normalize (iteTm b no yes) c .tag
  obtain ⟨n,g⟩ := rank_exists l
  obtain ⟨i⟩ := g n (Nat.le_refl _)
  rcases refute_or_accept (naming c) i with u | ⟨d,r⟩
  · exact .inl (flip_back b (e.trans u))
  obtain ⟨M,m,v,w⟩ := Samples.witness (Diagrams.realize c i d r)
  rcases h M m with a | q
  · have k := (eta_finite e M m v).trans w
    rw [Probes.eval_if,sound (V := emptyAtoms) a v] at k
    cases k
  · exact .inr q

theorem simple (a : Simple A) {s t : Tm [Z] A} (h : Ready P s t) : BetaEta s t ∨ P := by
  have k : ∀ ⦃B⦄, Var [Z] B → Simple B := by
    intro B v
    cases v with
    | vz => exact .point
    | vs w => cases w
  have c : ∀ ⦃B⦄, Var [.arr A two,Z] B → Simple B := by
    intro B v
    cases v with
    | vz => exact .arr a .tag
    | vs w => exact k w
  let x := app (var .vz) (s.wk (B := .arr A two))
  let y := app (var .vz) (t.wk (B := .arr A two))
  have w : Ready P x y := (rules P).applyBoth ((rules P).refl _) ((rules P).wk h)
  have e := (rules P).replace
    ((rules P).refl (Probes.same (var .vz) (var (.vs .vz)) : Tm [two,two] two))
    (Sub.cons x (Sub.cons y .nil)) (Sub.cons y (Sub.cons y .nil)) (by
      intro A v
      cases v with
      | vz => exact w
      | vs u => cases u with
        | vz => exact (rules P).refl _
        | vs j => cases j)
  simp only [Probes.same,ite_sub,sub,Sub.cons,yes,no] at e
  have z := boolean c (Probes.same x y) ((rules P).trans e (under ((equal_test y y).mp (.refl _))))
  exact z.imp (fun d => Tracking.cancellation ((equal_test _ _).mpr d)) id

/-! Transport the alternative through products, local retractions,
    abstraction, signed interfaces and the atom case rule. -/
open Support

theorem block (a : Block A) {s t : Tm [Z] A} (h : Ready P s t) : BetaEta s t ∨ P := by
  induction a with
  | leaf d => exact simple d h
  | prod _ _ i j =>
    rcases i (s := s.fst) (t := t.fst) ((rules P).plug (.fst .here) h) with l | p
    · have r := j (s := s.snd) (t := t.snd) ((rules P).plug (.snd .here) h)
      exact r.imp (fun g => (Conv.prodη rfl s).trans ((pairCongr l g).trans (Conv.prodη rfl t).symm)) id
    · exact .inr p

theorem point (a : OneName (names A)) {s t : Tm [Z] A} (h : Ready P s t) : BetaEta s t ∨ P := by
  rcases classify a with ⟨⟨n⟩⟩ | ⟨_,B,b,⟨r⟩⟩
  · exact .inl (.zeroη rfl (app n s) _ _)
  have d : Ready P (SyntaxRel.run r.enc .ids s) (SyntaxRel.run r.enc .ids t) := by
    apply (rules P).replace ((rules P).refl r.enc) (Sub.cons s .ids) (Sub.cons t .ids)
    intro C x
    cases x with
    | vz => exact h
    | vs => exact (rules P).refl _
  exact (block b d).imp (fun y => (r.back .ids s).symm.trans
    ((change_input r.dec y .ids).trans (r.back .ids t))) id

theorem abstract_all (z : Tm Δ Z) (c : OneName (Γ.flatMap names)) (a : OneName (names A))
    (h : Ready P s t) (σ : Sub Γ Δ) : BetaEta (s.sub σ) (t.sub σ) ∨ P := by
  induction Γ generalizing A with
  | nil =>
    rcases point a ((rules P).wk (B := Z) h) with p | q
    · have k := betaEta_sub p (Sub.cons z σ)
      rw [wk_cons,wk_cons] at k
      exact .inl k
    · exact .inr q
  | cons B Γ ih =>
    let τ : Sub Γ Δ := fun _ x => σ (.vs x)
    have p := ih (s := lam s) (t := lam t) (fun i d => c i (List.mem_append_right _ d))
      (fun i d => (List.mem_append.mp d).elim
        (fun v => c i (List.mem_append_left _ v)) (a i))
      ((rules P).plug (.lam .here) h) τ
    refine p.imp (fun u => ?_) id
    have k := (theory true).applyBoth u (.refl (σ .vz))
    have l := Conv.appβ (e := true) (s.sub (τ.up B)) (σ .vz)
    have r := Conv.appβ (e := true) (t.sub (τ.up B)) (σ .vz)
    rw [fill_up,Sub.eta] at l r
    exact l.symm.trans (k.trans r)

theorem signed (d : SignedInterface Γ A) (h : Ready P s t) : BetaEta s t ∨ P := by
  obtain ⟨w,m⟩ := Transfer.markable d
  have v := abstract_all (var .vz : Tm (Z :: ctx (Transfer.family w Z) Γ) Z)
    (point_context w Γ) (point_family w A)
    (reindex (Transfer.family w Z) h) .shift
  rw [shift_eq,shift_eq] at v
  exact v.imp (unbundle m) id

theorem split_atoms (xs : List Nat) (h : Ready P s t)
    (left : ∀ i ∈ Γ.flatMap names ++ names A, i ∈ xs ∨ Knows Γ i) : BetaEta s t ∨ P := by
  induction xs generalizing Γ with
  | nil =>
    apply signed _ h
    intro i e
    exact (left i e).resolve_left (by simp)
  | cons i xs ih =>
    have l := ih ((rules P).wk (B := .atom i) h) (by
      intro j e
      by_cases q : j = i
      · subst j; exact .inr (.inl ⟨var .vz⟩)
      · have k : j ∈ Γ.flatMap names ++ names A := by simpa [names,q] using e
        rcases left j k with u | v
        · exact .inl ((List.mem_cons.mp u).resolve_left q)
        · exact .inr v.weaken)
    have r := ih ((rules P).wk (B := neg (.atom i)) h) (by
      intro j e
      by_cases q : j = i
      · subst j; exact .inr (.inr ⟨var .vz⟩)
      · have k : j ∈ Γ.flatMap names ++ names A := by simpa [names,neg,q] using e
        rcases left j k with u | v
        · exact .inl ((List.mem_cons.mp u).resolve_left q)
        · exact .inr v.weaken)
    exact l.elim (fun v => r.imp (Tracking.atomCase s t i v) id) Or.inr


theorem alternative (s t : Tm Γ A) :
    BetaEta s t ∨ ∃ M, GroundMap M ∧ Nonempty (Separator M s t) := by
  apply split_atoms (Γ.flatMap names ++ names A) _ (fun _ h => .inl h)
  intro M m
  cases atModel m s t with
  | all h => exact .inl (ground_complete (m.cx Γ) (m.ty A) _ _ h)
  | found d => exact .inr ⟨M,m,⟨d⟩⟩

theorem positive : PositiveSeparation :=
  fun _ _ s t ne => (alternative s t).resolve_left ne

theorem collapse {R : Rel} (h : Theory R) (a : Ambiguous R)
    {s t : Tm Γ A} (p : R s t) (ne : ¬ BetaEta s t) : Total R := by
  obtain ⟨_,_,⟨w⟩⟩ := positive ne
  exact w.collapse h a p

end P15.Witness
