import P15.Probes

/-! Lifting agreement under an additional argument to agreement
    on both mixed branches of a pair of constant-function tests. -/
namespace P15.Probes
open Tm
variable {Γ Δ : Cx} {A : Ty}

def same (x y : Tm Γ two) := iteTm x y (iteTm y no yes)
def checkBoth (u v w z : Tm Γ two) := iteTm (same u v) (same w z) no
def quad (a b l u w r : Tm Γ two) := iteTm a (iteTm b l u) (iteTm b w r)

theorem gate_yes (u w : Tm Γ two) : BetaEta (checkBoth u u w w) yes := by
  let x := (var .vz : Tm [two,two] two)
  let y := (var (.vs .vz) : Tm [two,two] two)
  have h : BetaEta (checkBoth x x y y) yes := by
    apply ground_complete (by simp [GroundCtx,two,Ty.ground]) (by exact ⟨trivial,trivial⟩)
    intro g
    simp only [x,y,checkBoth,same,iteTm,eval,eval_wk]
    cases g .vz <;> cases g (.vs .vz) <;> rfl
  have k := betaEta_sub h (Sub.cons u (Sub.cons w .nil))
  simp only [checkBoth,same,ite_sub] at k
  exact k

theorem gate_wk {u v w z : Tm Γ two} (h : BetaEta (u.wk (B := A)) v.wk)
    (k : BetaEta (w.wk (B := A)) z.wk) :
    BetaEta ((checkBoth u v w z).wk (B := A)) yes := by
  have p : BetaEta (checkBoth (u.wk (B := A)) v.wk w.wk z.wk) (checkBoth v.wk v.wk z.wk z.wk) := by
    let σ := Sub.cons w.wk (Sub.cons z.wk (Sub.nil (Γ := A :: Γ)))
    let τ := Sub.cons z.wk (Sub.cons z.wk (Sub.nil (Γ := A :: Γ)))
    have e := (theory true).replace (.refl (checkBoth v₁ v₂ v₃ v₄))
      (Sub.cons u.wk (Sub.cons v.wk σ)) (Sub.cons v.wk (Sub.cons v.wk τ)) (by
        intro B x
        cases x with
        | vz => exact h
        | vs x => cases x with
          | vz => exact .refl _
          | vs x => cases x with
            | vz => exact k
            | vs x => cases x with
              | vz => exact .refl _
              | vs x => cases x)
    simp only [checkBoth,same,ite_sub] at e
    exact e
  unfold checkBoth same at *
  simp only [ite_wk]
  exact p.trans (gate_yes _ _)

abbrev Eight := [two,two,two,two,two,two,two,two]

set_option maxHeartbeats 3000000 in
theorem gated_pair (a b l u v w z r : Tm Γ two) :
    let q := iteTm (checkBoth u v w z) a b
    BetaEta (quad q b l u w r) (quad q b l v z r) := by
  let x := (var .vz : Tm Eight two)
  let y := (var (.vs .vz) : Tm Eight two)
  let i := (var (.vs (.vs .vz)) : Tm Eight two)
  let j := (var (.vs (.vs (.vs .vz))) : Tm Eight two)
  let k := (var (.vs (.vs (.vs (.vs .vz)))) : Tm Eight two)
  let n := (var (.vs (.vs (.vs (.vs (.vs .vz))))) : Tm Eight two)
  let f := (var (.vs (.vs (.vs (.vs (.vs (.vs .vz)))))) : Tm Eight two)
  let g := (var (.vs (.vs (.vs (.vs (.vs (.vs (.vs .vz))))))) : Tm Eight two)
  let p := iteTm (checkBoth i j k n) x y
  have h : BetaEta (quad p y f i k g) (quad p y f j n g) := by
    apply ground_complete (by simp [GroundCtx,Eight,two,Ty.ground]) (by exact ⟨trivial,trivial⟩)
    intro d
    simp only [quad,p,x,y,i,j,k,n,f,g,checkBoth,same,iteTm,eval,eval_wk]
    cases d .vz <;> cases d (.vs .vz) <;> cases d (.vs (.vs .vz)) <;>
      cases d (.vs (.vs (.vs .vz))) <;> cases d (.vs (.vs (.vs (.vs .vz)))) <;>
      cases d (.vs (.vs (.vs (.vs (.vs .vz))))) <;> rfl
  let σ : Sub Eight Γ := .cons a (.cons b (.cons u (.cons v (.cons w (.cons z (.cons l (.cons r .nil)))))))
  have e := betaEta_sub h σ
  simp only [quad,p,checkBoth,same,ite_sub] at e
  exact e

theorem mixed (f : Tm Γ (Observer A)) (l r : Tm Γ two)
    {u v w z : Tm Γ two} (h : BetaEta (u.wk (B := A)) v.wk)
    (k : BetaEta (w.wk (B := A)) z.wk) :
    BetaEta (quad (oneTest f) (otherTest f) l u w r) (quad (oneTest f) (otherTest f) l v z r) := by
  let p := checkBoth u v w z
  let a := oneTest f
  let b := otherTest f
  let x : Tm Γ (.arr A two) := lam yes
  let y : Tm Γ (.arr A two) := lam no
  have m : BetaEta (iteTm p x y) x := by
    refine (Conv.arrη rfl _).trans ((lamCongr ?_).trans (Conv.arrη rfl x).symm)
    rw [ite_wk]
    exact (moveCaseFun _ _ _ _).trans ((iteScrut _ _ (gate_wk h k)).trans (iteLeft _ _ _))
  have e : BetaEta (iteTm p a b) a :=
    (moveCaseArg _ f x y).trans ((theory true).applyBoth (.refl f) m)
  exact (iteScrut _ _ e).symm.trans ((gated_pair a b l u v w z r).trans (iteScrut _ _ e))

end P15.Probes
