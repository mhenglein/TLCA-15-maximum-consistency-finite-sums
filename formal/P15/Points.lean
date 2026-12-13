import P15.Support

namespace P15
open Tm

/-- The type of a refutation with any finite number of arguments. -/
def Negative : Ty → Prop
  | .zero => True
  | .arr _ B => Negative B
  | _ => False

def Covered (U : List Nat) (A : Ty) := ∀ i ∈ Support.names A, i ∈ U

/-- U names the atoms whose interpretation may be empty. -/
def Basic (U : List Nat) (A : Ty) :=
  (∃ i, A = .atom i) ∨ (Negative A ∧ Covered U A)

def BasisCtx (U : List Nat) (Γ : Cx) := ∀ ⦃A⦄, Var Γ A → Basic U A

def Tested (U : List Nat) (Γ : Cx) : Prop := ∀ ⦃A⦄ (s t : Tm Γ A),
  (∀ Δ, BasisCtx U Δ → ∀ σ : Sub Γ Δ, BetaEta (s.sub σ) (t.sub σ)) → BetaEta s t

variable {Γ Δ : Cx} {A B C : Ty} {U : List Nat}

theorem BasisCtx.nil : BasisCtx U [] := fun _ x => nomatch x

theorem BasisCtx.cons (h : BasisCtx U Γ) (a : Basic U A) : BasisCtx U (A :: Γ) := by
  intro B v
  cases v with
  | vz => exact a
  | vs x => exact h x

theorem BasisCtx.tested (a : BasisCtx U Γ) : Tested U Γ := by
  intro A s t h
  have e := h _ a .ids
  rw [sub_ids, sub_ids] at e
  exact e

theorem Negative.good (a : Negative A) (z : Tm Γ .zero → False) (t : Tm Γ A) : Good A t := by
  induction A with
  | zero => exact z t
  | arr X Y _ ih => exact fun x _ => ih a (app t x)
  | atom | prod | sum | one => cases a

theorem BasisCtx.good (a : BasisCtx U Γ) (z : Tm Γ .zero → False) (t : Tm Γ A) :
    Good A t := by
  have p : ∀ ⦃B⦄ (v : Var Γ B), Good B (var v) := by
    intro B v
    rcases a v with ⟨i,rfl⟩ | ⟨n,_⟩
    · exact ⟨v, .refl _⟩
    · exact n.good z _
  have h := fundamental t .ids p
  rw [sub_ids] at h
  exact h

theorem lam_injective {s t : Tm (A :: Γ) B} (p : BetaEta (lam s) (lam t)) :
    BetaEta s t := by
  have e := (theory true).applyBoth (betaEta_sub p (Sub.shift (A := A))) (.refl (var .vz))
  have reduce (x : Tm (A :: Γ) B) :
      BetaEta (app ((lam x).sub (Sub.shift (A := A))) (var .vz)) x := by
    have b := Conv.appβ (e := true) (x.sub ((Sub.shift (A := A)).up A)) (var .vz)
    rw [fill_up, ← via, via_var] at b
    exact b
  exact (reduce s).symm.trans (e.trans (reduce t))

theorem Tested.basic (h : Tested U Γ) (a : Basic U A) : Tested U (A :: Γ) := by
  intro C s t e
  apply lam_injective
  apply h
  intro Δ d σ
  exact lamCongr (e _ (d.cons a) (σ.up _))

theorem Tested.byDense (h : Tested U Γ) (a : Dense A) : Tested U (A :: Γ) := by
  intro B s t e
  apply a
  intro x
  apply h
  intro Δ d σ
  rw [fill, fill, sub_sub, sub_sub]
  exact e _ d _

theorem Tested.prod (h : Tested U (A :: B :: Γ)) : Tested U (.prod A B :: Γ) := by
  intro C s t e
  have k : BetaEta (s.sub (unpack A B Γ)) (t.sub (unpack A B Γ)) := by
    apply h
    intro Δ d σ
    rw [sub_sub, sub_sub]
    exact e _ d _
  exact (repack s).trans ((betaEta_sub k _).trans (repack t).symm)

theorem Tested.sum (h : Tested U (A :: Γ)) (k : Tested U (B :: Γ)) : Tested U (.sum A B :: Γ) := by
  intro C s t e
  apply sum_cases
  · apply h
    intro Δ d σ
    rw [via, via, sub_sub, sub_sub]
    exact e _ d _
  · apply k
    intro Δ d σ
    rw [via, via, sub_sub, sub_sub]
    exact e _ d _

theorem Tested.retract (h : Tested U (B :: Γ)) (r : Retraction A B) : Tested U (A :: Γ) := by
  intro C s t e
  let d := r.dec.act (var .vz : Tm (B :: Γ) B)
  let x := r.enc.act (var .vz : Tm (A :: Γ) A)
  have p : BetaEta (s.via d) (t.via d) := by
    apply h
    intro Δ a σ
    rw [via, via, sub_sub, sub_sub]
    exact e _ a _
  have back (v : Tm (A :: Γ) C) : BetaEta ((v.via d).via x) v := by
    rw [via_via]
    have k : d.via x = r.dec.act x := r.dec.natural _ _
    rw [k]
    have a := change_input v (r.retract (var .vz : Tm (A :: Γ) A)) .shift
    exact a.trans (by rw [← via, via_var]; exact .refl _)
  exact (back s).symm.trans ((betaEta_sub p (Sub.cons x .shift)).trans (back t))

/-- Data inputs may have atoms, including in the result of functions on
    ground types. More generally the property descends along retracts. -/
def DataInput (U : List Nat) (A : Ty) : Prop := ∀ ⦃Γ⦄, Tested U Γ → Tested U (A :: Γ)

theorem dataAtom (i : Nat) : DataInput U (.atom i) := fun _ t => t.basic (.inl ⟨i,rfl⟩)
theorem dataZero : DataInput U .zero := fun _ t => t.byDense denseZero
theorem dataOne : DataInput U .one := fun _ t => t.byDense denseOne
theorem DataInput.prod (a : DataInput U A) (b : DataInput U B) : DataInput U (.prod A B) :=
  fun _ h => (a (b h)).prod
theorem DataInput.sum (a : DataInput U A) (b : DataInput U B) : DataInput U (.sum A B) :=
  fun _ h => (a h).sum (b h)
theorem DataInput.retract (r : Retraction A B) (b : DataInput U B) : DataInput U A :=
  fun _ h => (b h).retract r

theorem dataArrow (a : Small A) (b : DataInput U B) : DataInput U (.arr A B) := by
  induction a generalizing B with
  | zero => exact .retract (fromZero _) dataOne
  | one => exact .retract (fromOne _) b
  | sum _ _ i j => exact .retract (fromSum _ _ _) (.prod (i b) (j b))
  | prod _ _ i j => exact .retract (fromProd _ _ _) (i (j b))
  | retract r _ i => exact .retract (r.domain _) (i b)

end P15
