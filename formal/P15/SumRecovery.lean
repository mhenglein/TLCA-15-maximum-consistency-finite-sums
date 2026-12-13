import P15.BooleanCase

/-! A sum can be compared by its tag and two projections with
    arbitrary defaults. No default is required in the original context. -/
namespace P15.Guarded
open Tm Probes
variable {Γ Δ : Cx} {A B : Ty}

def tag (s : Tm Γ (.sum A B)) : Tm Γ two := split s yes no
def getL (s : Tm Γ (.sum A B)) (a : Tm Γ A) : Tm Γ A := split s (var .vz) a.wk
def getR (s : Tm Γ (.sum A B)) (b : Tm Γ B) : Tm Γ B := split s b.wk (var .vz)

def combine (s t : Tm Γ (.sum A B)) : Tm Γ (.sum A B) :=
  split s (left (getL t.wk (var .vz))) (right (getR t.wk (var .vz)))

def choose (s t : Tm Γ (.sum A B)) : Tm Γ (.sum A B) :=
  iteTm (same (tag s) (tag t)) t s

theorem combine_sub (s t : Tm Γ (.sum A B)) (σ : Sub Γ Δ) :
    (combine s t).sub σ = combine (s.sub σ) (t.sub σ) := by
  simp only [combine,getL,getR,sub,wk_sub,Sub.up]

theorem choose_sub (s t : Tm Γ (.sum A B)) (σ : Sub Γ Δ) :
    (choose s t).sub σ = choose (s.sub σ) (t.sub σ) := by
  simp only [choose,same,tag,ite_sub,sub,yes,no]

theorem left_get (x : Tm Γ A) (y : Tm Γ (.sum A B)) :
    BetaEta (combine (left x) y) (left (getL y x)) := by
  unfold combine
  refine (Conv.leftβ _ _ _).trans ?_
  simp only [fill,getL,sub,wk_cons,sub_ids,wk_sub,Sub.cons,Sub.up]
  exact .refl _

theorem right_get (x : Tm Γ B) (y : Tm Γ (.sum A B)) :
    BetaEta (combine (right x) y) (right (getR y x)) := by
  unfold combine
  refine (Conv.rightβ _ _ _).trans ?_
  simp only [fill,getR,sub,wk_cons,sub_ids,wk_sub,Sub.cons,Sub.up]
  exact .refl _

theorem choose_tags (s t : Tm Γ (.sum A B)) {a b : Tm Γ two}
    (p : BetaEta (tag s) a) (q : BetaEta (tag t) b) :
    BetaEta (choose s t) (iteTm (same a b) t s) :=
  iteScrut _ _ ((iteScrut _ _ p).trans
    (LongForms.ite_congr _ q (iteScrut _ _ q)))

theorem LL (x y : Tm Γ A) : BetaEta (combine (B := B) (left x) (left y))
    (choose (left x) (left y)) := by
  have k := choose_tags (B := B) (left x) (left y) (a := yes) (b := yes)
    (.leftβ _ _ _) (.leftβ _ _ _)
  refine Conv.trans ((left_get _ _).trans ?_) (k.trans
    ((iteScrut _ _ (iteLeft star yes _)).trans (iteLeft _ _ _))).symm
  exact Conv.plug (.left (C := B) .here)
    (Conv.leftβ y (var .vz) (x.wk (B := B)))

theorem LR (x : Tm Γ A) (y : Tm Γ B) : BetaEta (combine (left x) (right y))
    (choose (left x) (right y)) := by
  have k := choose_tags (left x) (right y) (a := yes) (b := no)
    (.leftβ _ _ _) (.rightβ _ _ _)
  refine Conv.trans ((left_get _ _).trans ?_) (k.trans
    ((iteScrut _ _ (iteLeft star no _)).trans (iteRight _ _ _))).symm
  have d := Conv.rightβ (e := true) y (var .vz : Tm (A :: Γ) A) x.wk
  rw [dropBinder] at d
  exact Conv.plug (.left (C := B) .here) d

theorem RL (x : Tm Γ B) (y : Tm Γ A) : BetaEta (combine (right x) (left y))
    (choose (right x) (left y)) := by
  have k := choose_tags (right x) (left y) (a := no) (b := yes)
    (.rightβ _ _ _) (.leftβ _ _ _)
  refine Conv.trans ((right_get _ _).trans ?_) (k.trans
    ((iteScrut _ _ ((iteRight star _ _).trans (iteLeft _ _ _))).trans (iteRight _ _ _))).symm
  have d := Conv.leftβ (e := true) y x.wk (var .vz : Tm (B :: Γ) B)
  rw [dropBinder] at d
  exact Conv.plug (.right (B := A) .here) d

theorem RR (x y : Tm Γ B) : BetaEta (combine (A := A) (right x) (right y))
    (choose (right x) (right y)) := by
  have k := choose_tags (A := A) (right x) (right y) (a := no) (b := no)
    (.rightβ _ _ _) (.rightβ _ _ _)
  refine Conv.trans ((right_get _ _).trans ?_) (k.trans
    ((iteScrut _ _ ((iteRight star _ _).trans (iteRight _ _ _))).trans (iteLeft _ _ _))).symm
  exact Conv.plug (.right (B := A) .here)
    (Conv.rightβ y (x.wk (B := A)) (var .vz))

theorem combine_eq (s t : Tm Γ (.sum A B)) : BetaEta (combine s t) (choose s t) := by
  have branch {Γ : Cx} (a : Tm Γ A) (v : Tm Γ (.sum A B)) :
      BetaEta (combine (left a) v) (choose (left a) v) := by
    have h : BetaEta (combine (left a.wk) (var .vz : Tm (.sum A B :: Γ) _))
        (choose (left a.wk) (var .vz)) := by
      apply sum_cases <;> simp only [via,combine_sub,choose_sub,sub,wk_cons,shift_eq,Sub.cons]
      · exact LL _ _
      · exact LR _ _
    have k := betaEta_sub h (Sub.cons v .ids)
    simp only [combine_sub,choose_sub,sub,wk_cons,sub_ids,Sub.cons] at k
    exact k
  have other {Γ : Cx} (b : Tm Γ B) (v : Tm Γ (.sum A B)) :
      BetaEta (combine (right b) v) (choose (right b) v) := by
    have h : BetaEta (combine (right b.wk) (var .vz : Tm (.sum A B :: Γ) _))
        (choose (right b.wk) (var .vz)) := by
      apply sum_cases <;> simp only [via,combine_sub,choose_sub,sub,wk_cons,shift_eq,Sub.cons]
      · exact RL _ _
      · exact RR _ _
    have k := betaEta_sub h (Sub.cons v .ids)
    simp only [combine_sub,choose_sub,sub,wk_cons,sub_ids,Sub.cons] at k
    exact k
  have h : BetaEta (combine (var .vz : Tm (.sum A B :: Γ) _) t.wk) (choose (var .vz) t.wk) := by
    apply sum_cases <;> simp only [via,combine_sub,choose_sub,sub,wk_cons,shift_eq,Sub.cons]
    · exact branch _ _
    · exact other _ _
  have k := betaEta_sub h (Sub.cons s .ids)
  simp only [combine_sub,choose_sub,sub,wk_cons,sub_ids,Sub.cons] at k
  exact k

theorem recover_sum (s t : Tm Γ (.sum A B)) (e : BetaEta (tag s) (tag t))
    (l : BetaEta (getL s.wk (var .vz)) (getL t.wk (var .vz)))
    (r : BetaEta (getR s.wk (var .vz)) (getR t.wk (var .vz))) : BetaEta s t := by
  have law (u v : Tm Γ (.sum A B)) (p : BetaEta (tag u) (tag v)) :
      BetaEta (combine u v) v :=
    (combine_eq u v).trans ((iteScrut _ _ ((equal_test _ _).mp p)).trans (iteLeft _ _ _))
  have k : BetaEta (combine s s) (combine s t) :=
    splitCongr (Conv.plug (.left (C := B) .here) l) (Conv.plug (.right (B := A) .here) r)
  exact (law s s (.refl _)).symm.trans (k.trans (law s t e))

end P15.Guarded
