import P15.Density

namespace P15
open Tm
variable {Γ : Cx} {A B C : Ty}

def unpack (A B : Ty) (Γ : Cx) : Sub (.prod A B :: Γ) (A :: B :: Γ) :=
  .cons (pair (var .vz) (var (.vs .vz))) (fun _ x => .var (.vs (.vs x)))

def pack (A B : Ty) (Γ : Cx) : Sub (A :: B :: Γ) (.prod A B :: Γ) :=
  .cons (fst (var .vz)) (.cons (snd (var .vz)) .shift)

theorem unpackClosed (s : Tm (.prod A B :: Γ) C) (x : Tm [] A) (y : Tm [] B) :
    ((s.sub (unpack A B Γ)).fill (x.sub .nil)).fill (y.sub .nil) =
      s.fill ((pair x y).sub .nil) := by
  simp only [fill, sub_sub]
  congr 1
  funext _ v
  cases v with
  | vz =>
    change pair ((x.sub (Sub.nil (Γ := B :: Γ))).sub (Sub.cons (y.sub .nil) .ids)) (y.sub .nil) =
      pair (x.sub .nil) (y.sub .nil)
    rw [sub_sub, Sub.nil_unique (Sub.comp Sub.nil (Sub.cons (y.sub (Sub.nil (Γ := Γ))) .ids))]
  | vs => rfl

theorem repack (s : Tm (.prod A B :: Γ) C) :
    BetaEta s ((s.sub (unpack A B Γ)).sub (pack A B Γ)) := by
  rw [sub_sub]
  have h := (theory true).replace (.refl s) Sub.ids ((unpack A B Γ).comp (pack A B Γ))
    (by
      intro X v
      cases v with
      | vz => exact .prodη rfl (var .vz)
      | vs => exact .refl _)
  rw [sub_ids] at h
  exact h

theorem Dense.prod (a : Dense A) (b : Dense B) : Dense (.prod A B) := by
  intro Γ C s t h
  have e : BetaEta (s.sub (unpack A B Γ)) (t.sub (unpack A B Γ)) := by
    apply a
    intro x
    apply b
    intro y
    rw [unpackClosed, unpackClosed]
    exact h _
  exact (repack s).trans ((betaEta_sub e _).trans (repack t).symm)

end P15
