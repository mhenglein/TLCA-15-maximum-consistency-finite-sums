import P15.ChangeTypes
import P15.Guard

/-! Retractions with parameters. They change the type of the question
    without changing the internal annotations of its terms. -/
namespace P15.SyntaxRel
open Tm Support
variable {Γ Δ : Cx} {A B C X Y : Ty}

theorem run_via_same (l : Tm (B :: Γ) C) (f : Tm (A :: Γ) B)
    (σ : Sub Γ Δ) (x : Tm Δ A) :
    run (l.via f) σ x = run l σ (run f σ x) := by
  unfold via run
  rw [sub_sub]
  congr 1
  funext _ w
  cases w <;> rfl

structure LocalRet (Γ : Cx) (A B : Ty) where
  enc : Tm (A :: Γ) B
  dec : Tm (B :: Γ) A
  back : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A), BetaEta (run dec σ (run enc σ x)) x

def LocalRet.id (Γ : Cx) (A : Ty) : LocalRet Γ A A :=
  ⟨var .vz,var .vz,fun _ _ _ => .refl _⟩

def LocalRet.thenRet (a : LocalRet Γ A B) (b : LocalRet Γ B C) : LocalRet Γ A C where
  enc := b.enc.via a.enc
  dec := a.dec.via b.dec
  back := by
    intro Δ σ x
    rw [run_via_same,run_via_same]
    exact (change_input a.dec (b.back σ _) σ).trans (a.back σ x)

def LocalRet.prod (a : LocalRet Γ A X) (b : LocalRet Γ B Y) :
    LocalRet Γ (.prod A B) (.prod X Y) where
  enc := mapProd a.enc b.enc
  dec := mapProd a.dec b.dec
  back := by
    intro Δ σ x
    rw [run_prod,run_prod]
    refine Conv.trans (pairCongr ?_ ?_) (Conv.prodη rfl x).symm
    · exact (change_input a.dec (.fstβ _ _) σ).trans (a.back σ _)
    · exact (change_input b.dec (.sndβ _ _) σ).trans (b.back σ _)

def LocalRet.arr (a : LocalRet Γ A X) (b : LocalRet Γ B Y) :
    LocalRet Γ (.arr A B) (.arr X Y) where
  enc := mapArr a.dec b.enc
  dec := mapArr a.enc b.dec
  back := by
    intro Δ σ f
    refine (Conv.arrη rfl _).trans (Conv.trans (lamCongr ?_) (Conv.arrη rfl f).symm)
    let τ : Sub Γ (A :: Δ) := σ.comp .shift
    let x : Tm (A :: Δ) A := var .vz
    rw [← shift_eq,run_sub,run_sub,shift_eq]
    refine (run_arr _ _ _ _ _).trans ?_
    refine (change_input b.dec (run_arr a.dec b.enc τ f.wk (run a.enc τ x)) τ).trans ?_
    exact (b.back τ _).trans ((theory true).applyBoth (.refl _) (a.back τ x))

def noDomain (n : Tm Γ (neg A)) (B : Ty) : LocalRet Γ (.arr A B) .one where
  enc := star
  dec := lam (abort (app n.wk.wk (var .vz)))
  back := by
    intro Δ σ f
    refine (Conv.arrη rfl _).trans (Conv.trans (lamCongr ?_) (Conv.arrη rfl f).symm)
    exact .zeroη rfl (app (n.sub σ).wk (var .vz)) _ _

def casesMap (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) X) : Tm (.sum A B :: Γ) X :=
  split (var .vz) (l.sub (Sub.shift.up _)) (r.sub (Sub.shift.up _))

def byBranches (l : Tm (A :: Γ) X) (r : Tm (B :: Γ) X) (d : Tm (X :: Γ) (.sum A B))
    (p : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A), BetaEta (run d σ (run l σ x)) (left x))
    (q : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ B), BetaEta (run d σ (run r σ x)) (right x)) :
    LocalRet Γ (.sum A B) X where
  enc := casesMap l r
  dec := d
  back := by
    intro Δ σ x
    have k : BetaEta (d.via (casesMap l r)) (var .vz) := by
      apply sum_cases
      · change BetaEta (run (d.via _) .shift (left (var .vz))) (left (var .vz))
        rw [run_via_same]
        refine Conv.trans (change_input d ?_ .shift) (p .shift (var .vz))
        simp only [run,casesMap,sub,sub_sub,Sub.up_comp,Sub.cons]
        refine (Conv.leftβ _ _ _).trans ?_
        rw [fill_up]
        exact .refl _
      · change BetaEta (run (d.via _) .shift (right (var .vz))) (right (var .vz))
        rw [run_via_same]
        refine Conv.trans (change_input d ?_ .shift) (q .shift (var .vz))
        simp only [run,casesMap,sub,sub_sub,Sub.up_comp,Sub.cons]
        refine (Conv.rightβ _ _ _).trans ?_
        rw [fill_up]
        exact .refl _
    rw [← run_via_same]
    exact betaEta_sub k (.cons x σ)

def onlyLeft (A : Ty) (n : Tm Γ (neg B)) : LocalRet Γ (.sum A B) A :=
  byBranches (var .vz) (abort (app n.wk (var .vz))) (left (var .vz))
    (fun _ _ _ => .refl _) (fun _ σ x => .zeroη rfl (app (n.sub σ) x) _ _)

def onlyRight (n : Tm Γ (neg A)) (B : Ty) : LocalRet Γ (.sum A B) B :=
  byBranches (abort (app n.wk (var .vz))) (var .vz) (right (var .vz))
    (fun _ σ x => .zeroη rfl (app (n.sub σ) x) _ _) (fun _ _ _ => .refl _)

def withTag (a : Tm Γ A) (b : Tm Γ B) :
    LocalRet Γ (.sum A B) (.prod two (.prod A B)) := by
  let z : Tm (.prod two (.prod A B) :: Γ) _ := var .vz
  refine byBranches (pair yes (pair (var .vz) b.wk)) (pair no (pair a.wk (var .vz)))
    (iteTm z.fst (left z.snd.fst) (right z.snd.snd)) ?_ ?_
  · intro Δ σ x
    simp only [run,z,ite_sub,sub,Sub.cons,wk_cons,yes]
    refine (iteScrut _ _ (Conv.fstβ _ _)).trans ((iteLeft _ _ _).trans ?_)
    have h := Conv.sndβ (e := true) yes (pair x (b.sub σ))
    exact Conv.plug (.left (C := B) .here)
      ((Conv.plug (.fst .here) h).trans (Conv.fstβ x (b.sub σ)))
  · intro Δ σ x
    simp only [run,z,ite_sub,sub,Sub.cons,wk_cons,no]
    refine (iteScrut _ _ (Conv.fstβ _ _)).trans ((iteRight _ _ _).trans ?_)
    have h := Conv.sndβ (e := true) no (pair (a.sub σ) x)
    exact Conv.plug (.right (B := A) .here)
      ((Conv.plug (.snd .here) h).trans (Conv.sndβ (a.sub σ) x))

end P15.SyntaxRel
