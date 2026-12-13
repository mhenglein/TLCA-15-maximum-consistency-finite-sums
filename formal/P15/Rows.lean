import P15.ProbeSearch
import P15.Split

/-! For a row of a table, record the product of all domains at which
the two answers differ. This characterizes reachability and the exact
equations of paired tests. Observers are distinct, even at equal domains. -/
namespace P15.Probes

inductive Row : List Ty → Type where
  | nil : Row []
  | cons {A : Ty} {As : List Ty} (i j : Bool) (r : Row As) : Row (A :: As)

variable {Γ : Cx} {A P : Ty} {As : List Ty} {M : Assignment}

def Row.read : {As : List Ty} → Row As → Table As → Bool
  | [], .nil, s => s
  | _ :: _, .cons i j r, s => r.read (s i j)

def stepNeed (P A : Ty) (i j : Bool) : Ty :=
  if i = j then P else .prod P A

def Row.need : {As : List Ty} → Row As → Ty → Ty
  | [], .nil, P => P
  | A :: _, .cons i j r, P => r.need (stepNeed P A i j)

/-- Actual answers on the two constant functions at each level. -/
inductive Follows (Γ : Cx) (M : Assignment) :
    {As : List Ty} → Row As → Valuation (ctx M (As.map Observer ++ Γ)) → Prop where
  | nil (g : Valuation (ctx M Γ)) : Follows Γ M .nil g
  | cons {A : Ty} {As : List Ty} {i j : Bool} {r : Row As}
      {g : Valuation (ctx M (As.map Observer ++ Γ))}
      (h : Follows Γ M r g) (f : (D (A.inst M) → D two) → D two)
      (l : f (fun _ => run yes) = tag i) (u : f (fun _ => run no) = tag j) :
      Follows Γ M (.cons (A := A) i j r) (g.push (A := (Observer A).inst M) f)

theorem Follows.eval {r : Row As} {g : Valuation (ctx M (As.map Observer ++ Γ))}
    (h : Follows Γ M r g) (s : Table As) :
    ((programAt Γ As s).inst M).eval g = tag (r.read s) := by
  induction h with
  | nil g =>
    change Bool at s
    cases s <;> rfl
  | @cons A As i j r g _ f l u ih =>
    exact (node_eval (A := A) M (fun a b => programAt Γ As (s a b)) g f i j l u).trans
      (ih (s i j))

/-- Reconstruct observers from the inside out, passing the unused
    part of the product to the enclosing node. -/
theorem Row.realize (r : Row As) (g : Valuation (ctx M Γ)) (w : D ((r.need P).inst M)) :
    (∃ v, Follows Γ M r v) ∧ Nonempty (D (P.inst M)) := by
  induction r generalizing P with
  | nil => exact ⟨⟨g,.nil g⟩,⟨w⟩⟩
  | @cons A As i j r ih =>
    obtain ⟨⟨v,h⟩,⟨p⟩⟩ := ih (P := stepNeed P A i j) w
    cases i <;> cases j
    · exact ⟨⟨_,.cons h (fun _ => run no) rfl rfl⟩,⟨p⟩⟩
    · change D (P.inst M) × D (A.inst M) at p
      exact ⟨⟨_,.cons h (fun b => Sum.elim (fun _ => run no) (fun _ => run yes)
        (b p.2)) rfl rfl⟩,⟨p.1⟩⟩
    · change D (P.inst M) × D (A.inst M) at p
      exact ⟨⟨_,.cons h (fun b => b p.2) rfl rfl⟩,⟨p.1⟩⟩
    · exact ⟨⟨_,.cons h (fun _ => run yes) rfl rfl⟩,⟨p⟩⟩

theorem tag_inj {i j : Bool} (h : tag i = tag j) : i = j := by
  cases i <;> cases j <;> first | rfl | cases h

theorem step_point (m : GroundMap M) (p : D (P.inst M)) (i j : Bool)
    (f : (D (A.inst M) → D two) → D two)
    (l : f (fun _ => run yes) = tag i) (u : f (fun _ => run no) = tag j) :
    Nonempty (D ((stepNeed P A i j).inst M)) := by
  unfold stepNeed
  split
  · exact ⟨p⟩
  · rename_i ne
    cases (present (A.inst M) (m.ty A)).values.pointOrEmpty with
    | inl x => exact ⟨(p,x)⟩
    | inr z =>
      have e : (fun _ : D (A.inst M) => run yes) = (fun _ => run no) :=
        funext fun x => Empty.elim (z x)
      exact False.elim (ne (tag_inj (l.symm.trans ((congrArg f e).trans u))))

theorem Follows.points {r : Row As} {g : Valuation (ctx M (As.map Observer ++ Γ))}
    (h : Follows Γ M r g) (m : GroundMap M) (p : D (P.inst M)) :
    Nonempty (Valuation (ctx M Γ)) ∧ Nonempty (D ((r.need P).inst M)) := by
  induction h generalizing P with
  | nil g => exact ⟨⟨g⟩,⟨p⟩⟩
  | @cons A As i j r g _ f l u ih =>
    obtain ⟨w⟩ := step_point (A := A) (P := P) m p i j f l u
    exact ih (P := stepNeed P A i j) w

def Reachable (Γ : Cx) (r : Row As) : Prop :=
  ∃ M, GroundMap M ∧ ∃ v, Follows Γ M r v

theorem reachable_iff (Γ : Cx) (r : Row As) :
    Reachable Γ r ↔ (Tm (r.need .one :: Γ) .zero → False) := by
  constructor
  · rintro ⟨M,m,v,h⟩ z
    obtain ⟨⟨g⟩,⟨w⟩⟩ := h.points (P := .one) m ()
    exact Empty.elim ((z.inst M).eval (g.push (A := (r.need .one).inst M) w))
  · intro h
    let d := Support.repair units unitsGround (fun _ => ()) h
    let g : Valuation (ctx d.M Γ) := fun _ x => d.env (.vs x)
    exact ⟨d.M,d.ground,(r.realize (M := d.M) (Γ := Γ) (P := .one) g (d.env .vz)).1⟩

def RowsAgree (Γ : Cx) (P : Ty) (s t : Table As) : Prop :=
  ∀ r : Row As, (Tm (r.need P :: Γ) .zero → False) → r.read s = r.read t

theorem RowsAgree.under {s t : Table As} (h : RowsAgree Γ P s t) :
    Under P (programAt Γ As s) (programAt Γ As t) := by
  induction As generalizing P with
  | nil =>
    intro Δ σ p
    cases Support.find (P :: Γ) units unitsGround (fun _ => ()) with
    | inl z => exact .zeroη rfl (z.sub (.cons p σ)) _ _
    | inr d =>
      have e : s = t := h .nil (fun z => Empty.elim ((z.inst d.M).eval d.env))
      rw [e]
      exact .refl _
  | cons A As ih =>
    have sub (i j : Bool) :
        Under (stepNeed P A i j) (programAt Γ As (s i j)) (programAt Γ As (t i j)) :=
      ih (P := stepNeed P A i j) (s := s i j) (t := t i j)
        (fun r => h (.cons i j r))
    exact nodeUnder (A := A) (P := P) (s := fun i j => programAt Γ As (s i j))
      (t := fun i j => programAt Γ As (t i j))
      (sub true true) (sub true false) (sub false true) (sub false false)

/-- The row criterion has no reflection hypothesis. -/
theorem table_iff_rows (Γ : Cx) (As : List Ty) (s t : Table As) :
    BetaEta (programAt Γ As s) (programAt Γ As t) ↔
      ∀ r : Row As, (Tm (r.need .one :: Γ) .zero → False) → r.read s = r.read t := by
  constructor
  · intro e r c
    obtain ⟨M,m,v,h⟩ := (reachable_iff Γ r).mpr c
    exact tag_inj ((h.eval s).symm.trans ((eta_finite e M m v).trans (h.eval t)))
  · intro h
    have k : RowsAgree Γ .one s t := h
    simpa only [Tm.sub_ids] using k.under .ids .star

theorem table_iff_reachable (Γ : Cx) (As : List Ty) (s t : Table As) :
    BetaEta (programAt Γ As s) (programAt Γ As t) ↔
      ∀ r : Row As, Reachable Γ r → r.read s = r.read t := by
  simp only [table_iff_rows, reachable_iff]

end P15.Probes
