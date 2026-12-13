import P15.ArrowBasis

/-! Long forms over Z and Booleans. A neutral is a variable followed
    by arguments. A normal value is a lambda or a tree of Boolean
    observations with atomic leaves. No uniqueness is asserted. -/
namespace P15.LongForms
open Tm SyntaxRel

inductive Form : Bool → ∀ {Γ A}, Tm Γ A → Prop where
  | head (x : Var Γ A) (a : Simple A) : Form true (var x)
  | arg {f : Tm Γ (.arr A B)} {x : Tm Γ A} :
      Form true f → Form false x → Form true (app f x)
  | point {x : Tm Γ Z} : Form true x → Form false x
  | yes : Form false (yes (Γ := Γ))
  | no : Form false (no (Γ := Γ))
  | test {p : Tm Γ two} {s t : Tm Γ A} : A = Z ∨ A = two →
      Form true p → Form false s → Form false t → Form false (iteTm p s t)
  | abs {b : Tm (A :: Γ) B} : Simple A → Form false b → Form false (lam b)

variable {Γ Δ Θ : Cx} {A B C : Ty} {s t : Tm Γ A}

abbrev Head (s : Tm Γ A) := Form true s
abbrev Long (s : Tm Γ A) := Form false s

theorem ite_ren (p : Tm Γ two) (s t : Tm Γ A) (ρ : Ren Γ Δ) :
    (iteTm p s t).ren ρ = iteTm (p.ren ρ) (s.ren ρ) (t.ren ρ) := by
  simp only [iteTm,ren,wk_ren]

theorem Form.rename {b} (h : Form b s) (ρ : Ren Γ Δ) : Form b (s.ren ρ) := by
  induction h generalizing Δ with
  | head x a => exact .head (ρ x) a
  | arg _ _ i j => exact .arg (i ρ) (j ρ)
  | point _ i => exact .point (i ρ)
  | yes => exact .yes
  | no => exact .no
  | test a _ _ _ i j k => rw [ite_ren]; exact .test a (i ρ) (j ρ) (k ρ)
  | abs a _ i => exact .abs a (i (ρ.up _))

theorem as_sub (s : Tm Γ A) (ρ : Ren Γ Δ) : s.ren ρ = s.sub (ρ.thenSub .ids) := by
  rw [← ren_sub,sub_ids]

theorem rename_eq (h : BetaEta s t) (ρ : Ren Γ Δ) : BetaEta (s.ren ρ) (t.ren ρ) := by
  rw [as_sub,as_sub]
  exact betaEta_sub h _

theorem ren_id (s : Tm Γ A) : s.ren (fun _ x => x) = s := by
  rw [as_sub]
  exact sub_ids _

def HasForm (s : Tm Γ A) := ∃ u, Long u ∧ BetaEta s u

inductive Tree (P : Tm Γ A → Prop) (Q : Tm Γ B → Prop) : Tm Γ (.sum A B) → Prop where
  | left {x} : P x → Tree P Q (left x)
  | right {y} : Q y → Tree P Q (right y)
  | test {p : Tm Γ two} {s t : Tm Γ (.sum A B)} :
      Head p → Tree P Q s → Tree P Q t → Tree P Q (iteTm p s t)
  | conv {s t : Tm Γ (.sum A B)} : BetaEta s t → Tree P Q t → Tree P Q s

def Good : (A : Ty) → ∀ {Γ}, Tm Γ A → Prop
  | .atom i, _, t => i = 0 ∧ HasForm t
  | .zero, _, _ => False
  | .one, _, _ => True
  | .prod A B, _, t => Good A t.fst ∧ Good B t.snd
  | .sum A B, _, t => Tree (Good A) (Good B) t
  | .arr A B, Γ, f => ∀ ⦃Δ⦄ (ρ : Ren Γ Δ) (x : Tm Δ A),
      Good A x → Good B (app (f.ren ρ) x)

theorem Good.back (e : BetaEta s t) (h : Good A t) : Good A s := by
  induction A generalizing Γ with
  | atom =>
    obtain ⟨d,u,l,k⟩ := h
    exact ⟨d,u,l,e.trans k⟩
  | zero | one => exact h
  | prod _ _ i j => exact ⟨i (.plug (.fst .here) e) h.1,j (.plug (.snd .here) e) h.2⟩
  | sum => exact Tree.conv e h
  | arr _ _ _ j =>
    intro Δ ρ x a
    exact j (.plug (.appL .here x) (rename_eq e ρ)) (h ρ x a)

theorem Good.rename (h : Good A s) (ρ : Ren Γ Δ) : Good A (s.ren ρ) := by
  induction A generalizing Γ with
  | atom =>
    obtain ⟨d,u,l,k⟩ := h
    exact ⟨d,_,l.rename ρ,rename_eq k ρ⟩
  | zero | one => exact h
  | prod _ _ i j => exact ⟨i h.1 ρ,j h.2 ρ⟩
  | sum A B i j =>
    rw [Good] at h ⊢
    induction h with
    | left d => exact .left (i d ρ)
    | right d => exact .right (j d ρ)
    | test k _ _ p q => rw [ite_ren]; exact .test (k.rename ρ) p q
    | conv e _ p => exact .conv (rename_eq e ρ) p
  | arr =>
    intro Θ τ x a
    rw [ren_ren]
    exact h _ _ a

theorem ite_congr (p : Tm Γ two) {s s' t t' : Tm Γ A} (e : BetaEta s s') (d : BetaEta t t') :
    BetaEta (iteTm p s t) (iteTm p s' t') := splitCongr e.wk d.wk

/-- Push an arbitrary one-input observation through a Boolean test. -/
theorem observe (f : Tm (A :: Γ) B) (p : Tm Γ two) (s t : Tm Γ A) :
    BetaEta (f.fill (iteTm p s t)) (iteTm p (f.fill s) (f.fill t)) :=
  (Conv.appβ f _).symm.trans ((moveCaseArg p f.lam s t).symm.trans
    (ite_congr _ (.appβ _ _) (.appβ _ _)))

theorem Good.branch {p : Tm Γ two} (a : Head p) (u : Good A s) (v : Good A t) :
    Good A (iteTm p s t) := by
  induction A generalizing Γ with
  | atom i =>
    obtain ⟨rfl,x,h,k⟩ := u
    obtain ⟨_,y,l,d⟩ := v
    exact ⟨rfl,_,.test (.inl rfl) a h l,ite_congr p k d⟩
  | zero | one => exact u
  | prod A B i j =>
    exact ⟨Good.back (observe (fst (var .vz)) p s t) (i a u.1 v.1),
      Good.back (observe (snd (var .vz)) p s t) (j a u.2 v.2)⟩
  | sum => exact Tree.test a u v
  | arr A B _ j =>
    intro Δ ρ x d
    rw [ite_ren]
    exact Good.back (moveCaseFun _ _ _ _) (j (a.rename ρ) (u ρ x d) (v ρ x d))

theorem cases_fill (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C) (x : Tm Γ (.sum A B)) :
    (casesMap l r).fill x = split x l r := by
  simp only [casesMap,fill,sub,sub_sub,Sub.up_comp,Sub.cons]
  have k : (Sub.shift (Γ := Γ)).comp (Sub.cons x .ids) = .ids := rfl
  rw [k,Sub.ids_up,Sub.ids_up,sub_ids,sub_ids]

theorem good_split {x : Tm Γ (.sum A B)} (h : Good (.sum A B) x)
    (l : Tm (A :: Γ) C) (r : Tm (B :: Γ) C)
    (i : ∀ y, Good A y → Good C (l.fill y))
    (j : ∀ y, Good B y → Good C (r.fill y)) : Good C (split x l r) := by
  rw [Good] at h
  induction h with
  | left d => exact Good.back (.leftβ _ _ _) (i _ d)
  | right d => exact Good.back (.rightβ _ _ _) (j _ d)
  | @test p s t a _ _ u v =>
    have k := observe (casesMap l r) p s t
    simp only [cases_fill] at k
    exact Good.back k (Good.branch a u v)
  | conv e _ p => exact Good.back (.plug (.scrut .here l r) e) p

def EnvGood (σ : Sub Γ Δ) := ∀ ⦃A⦄ (x : Var Γ A), Good A (σ x)

theorem EnvGood.cons {σ : Sub Γ Δ} (h : EnvGood σ) {x : Tm Δ A}
    (a : Good A x) : EnvGood (.cons x σ) := by
  intro B v
  cases v with
  | vz => exact a
  | vs y => exact h y

theorem fundamental (s : Tm Γ A) (σ : Sub Γ Δ) (h : EnvGood σ) : Good A (s.sub σ) := by
  induction s generalizing Δ with
  | var x => exact h x
  | star => trivial
  | abort _ i => exact False.elim (i σ h)
  | pair _ _ i j => exact ⟨Good.back (.fstβ _ _) (i σ h),Good.back (.sndβ _ _) (j σ h)⟩
  | fst _ i => exact (i σ h).1
  | snd _ i => exact (i σ h).2
  | left _ i => exact Tree.left (i σ h)
  | right _ i => exact Tree.right (i σ h)
  | split _ l r d i j =>
    apply good_split (d σ h) (l.sub (σ.up _)) (r.sub (σ.up _))
    · intro y e
      rw [fill_up]
      exact i _ (h.cons e)
    · intro y e
      rw [fill_up]
      exact j _ (h.cons e)
  | lam s i =>
    intro Θ ρ x d
    simp only [sub,ren,sub_ren,Sub.up_ren]
    apply Good.back (.appβ _ _)
    rw [fill_up]
    have p : EnvGood (σ.thenRen ρ) := fun _ v => (h v).rename ρ
    exact i _ (p.cons d)
  | app _ _ i j =>
    have p := i σ h (fun _ x => x) _ (j σ h)
    rw [ren_id] at p
    exact p

theorem bool_reify {x : Tm Γ two} (h : Good two x) : HasForm x := by
  change Tree (Good .one) (Good .one) x at h
  induction h with
  | @left a _ =>
    exact ⟨yes,.yes,.plug (.left (C := .one) .here) (.oneη rfl a)⟩
  | @right a _ =>
    exact ⟨no,.no,.plug (.right (B := .one) .here) (.oneη rfl a)⟩
  | test a _ _ p q =>
    obtain ⟨s,i,u⟩ := p
    obtain ⟨t,j,v⟩ := q
    exact ⟨_,.test (.inr rfl) a i j,ite_congr _ u v⟩
  | conv e _ p =>
    obtain ⟨s,i,u⟩ := p
    exact ⟨s,i,e.trans u⟩

theorem bool_reflect {x : Tm Γ two} (h : Head x) : Good two x := by
  have k := sum_expand (var .vz : Tm (two :: Γ) two) x
  have l : BetaEta (left (var .vz) : Tm (.one :: Γ) two) yes :=
    .plug (.left (C := .one) .here) (.oneη rfl _)
  have r : BetaEta (right (var .vz) : Tm (.one :: Γ) two) no :=
    .plug (.right (B := .one) .here) (.oneη rfl _)
  have e : BetaEta x (iteTm x yes no) := k.trans (splitCongr l r)
  exact Good.back e (Tree.test h (Tree.left True.intro) (Tree.right True.intro))

theorem reify_reflect (a : Simple A) :
    (∀ ⦃Γ⦄ (s : Tm Γ A), Good A s → HasForm s) ∧
    (∀ ⦃Γ⦄ (s : Tm Γ A), Head s → Good A s) := by
  induction a with
  | point => exact ⟨fun _ _ h => h.2,fun _ x h => ⟨rfl,x,.point h,.refl _⟩⟩
  | tag => exact ⟨fun _ _ h => bool_reify h,fun _ _ h => bool_reflect h⟩
  | @arr A B a _ i j =>
    constructor
    · intro Γ s h
      let x := (var .vz : Tm (A :: Γ) A)
      have p := h (fun _ v => .vs v) x (i.2 x (.head .vz a))
      obtain ⟨u,l,e⟩ := j.1 _ p
      exact ⟨_,.abs a l,(Conv.arrη rfl s).trans (lamCongr e)⟩
    · intro Γ s h Δ ρ x d
      obtain ⟨y,l,e⟩ := i.1 x d
      exact Good.back ((theory true).applyBoth (.refl _) e)
        (j.2 _ (.arg (h.rename ρ) l))

theorem normalize (s : Tm Γ A) (c : ∀ ⦃B⦄, Var Γ B → Simple B)
    (a : Simple A) : HasForm s := by
  have h := fundamental s .ids (fun _ x =>
    (reify_reflect (c x)).2 _ (.head x (c x)))
  rw [sub_ids] at h
  exact (reify_reflect a).1 s h

def LongReflection : Prop :=
  ∀ ⦃A⦄ ⦃s t : Tm [Z] A⦄, Simple A → Long s → Long t → FiniteEq s t → BetaEta s t

theorem arrow_iff_long : ArrowReflection ↔ LongReflection := by
  constructor
  · exact fun h _ _ _ a _ _ e => h a e
  · intro h A s t a e
    have c : ∀ ⦃B⦄, Var [Z] B → Simple B := by
      intro B v
      cases v with
      | vz => exact .point
      | vs x => cases x
    obtain ⟨x,i,p⟩ := normalize s c a
    obtain ⟨y,j,q⟩ := normalize t c a
    have d := finite_candidate.trans (eta_finite p.symm) (finite_candidate.trans e (eta_finite q))
    exact p.trans ((h a i j d).trans q.symm)

theorem fixed_iff_long : Transfer.FixedReflection ↔ LongReflection :=
  fixed_iff_arrow.trans arrow_iff_long

theorem maximum_iff_long : Maximum BetaEta ↔ TwoInstances ∧ LongReflection := by
  rw [maximum_iff_arrow,arrow_iff_long]

end P15.LongForms
