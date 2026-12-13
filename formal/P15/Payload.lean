import P15.OnPath

/-! A fresh default for a sum payload can be discharged on a path
    that selected that side of the sum. -/
namespace P15.Tracking
open Tm SyntaxRel LongForms Guarded
variable {Γ Δ : Cx} {A B C : Ty} {x : Tm Γ (.sum A B)}
variable {s t : Tm Γ C} {p q : Tm Γ two}

theorem tag_cases (x : Tm Γ (.sum A B)) (s t : Tm Γ C) :
    BetaEta (iteTm (tag x) s t) (split x s.wk t.wk) := by
  let v : Tm (.sum A B :: Γ) (.sum A B) := var .vz
  have h : BetaEta (iteTm (tag v) s.wk t.wk) (split v s.wk.wk t.wk.wk) := by
    apply sum_cases <;> simp only [via,ite_sub,tag,v,sub,Sub.cons,wk_cons,shift_eq,wk_sub,yes,no]
    · refine (iteScrut _ _ (Conv.leftβ _ _ _)).trans ((iteLeft _ _ _).trans ?_)
      have k := Conv.leftβ (e := true) (var .vz : Tm (A :: Γ) A) s.wk.wk (t.wk.wk (B := B))
      rw [dropBinder] at k
      exact k.symm
    · refine (iteScrut _ _ (Conv.rightβ _ _ _)).trans ((iteRight _ _ _).trans ?_)
      have k := Conv.rightβ (e := true) (var .vz : Tm (B :: Γ) B) (s.wk.wk (B := A)) t.wk.wk
      rw [dropBinder] at k
      exact k.symm
  have e := betaEta_sub h (Sub.cons x .ids)
  simp only [v,ite_sub,tag,sub,Sub.cons,wk_cons,sub_ids,wk_sub,yes,no] at e
  exact e

theorem Along.ifLeft (h : Along p q yes) (s t : Tm Γ C) :
    Along p (iteTm q s t) s := by
  have k := h.use (iteTm (var .vz) s.wk t.wk)
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons] at k
  exact k.trans (.of (iteLeft _ _ _))

theorem Along.ifRight (h : Along p q no) (s t : Tm Γ C) :
    Along p (iteTm q s t) t := by
  have k := h.use (iteTm (var .vz) s.wk t.wk)
  simp only [fill,ite_sub,Tm.sub,wk_cons,sub_ids,Sub.cons] at k
  exact k.trans (.of (iteRight _ _ _))

theorem Along.popL (e : Along p (tag x) yes) (h : Along (p.wk (B := A)) s.wk t.wk) :
    Along p s t := by
  have d := h.eq
  rw [← ite_wk] at d
  have w : BetaEta (iteTm (tag x) (iteTm p s t) t) t :=
    (tag_cases _ _ _).trans ((splitCongr d (.refl _)).trans
      ((tag_cases _ _ _).symm.trans (stay _ _)))
  exact ((Below.le p).ifLeft s t).symm.trans
    ((e.ifLeft _ t).symm.trans (.of w))

theorem Along.popR (e : Along p (tag x) no) (h : Along (p.wk (B := B)) s.wk t.wk) :
    Along p s t := by
  have d := h.eq
  rw [← ite_wk] at d
  have w : BetaEta (iteTm (tag x) t (iteTm p s t)) t :=
    (tag_cases _ _ _).trans ((splitCongr (.refl _) d).trans
      ((tag_cases _ _ _).symm.trans (stay _ _)))
  exact ((Below.le p).ifLeft s t).symm.trans
    ((e.ifRight t _).symm.trans (.of w))

theorem Along.cover (x : Tm Γ (.sum A B))
    (l : Along ((thenAt p (tag x)).wk (B := A)) s.wk t.wk)
    (r : Along ((elseAt p (tag x)).wk (B := B)) s.wk t.wk) : Along p s t :=
  Along.cases (Along.popL (Along.litL p (tag x)) l) (Along.popR (Along.litR p (tag x)) r)

theorem Along.asLeft (e : Along p (tag x) yes) (a : Tm Γ A) :
    Along p (Tm.left (getL x a)) x := by
  have d : BetaEta (tag (Tm.left (B := B) a)) yes := .leftβ _ _ _
  have h := (left_get a x).symm.trans
    ((combine_eq _ _).trans (choose_tags _ _ d (.refl _)))
  have k : Along p (Probes.same yes (tag x)) yes :=
    (Along.of (iteLeft star _ _)).trans e
  exact (Along.of h).trans (k.ifLeft _ _)

theorem Along.asRight (e : Along p (tag x) no) (b : Tm Γ B) :
    Along p (Tm.right (getR x b)) x := by
  have d : BetaEta (tag (Tm.right (A := A) b)) no := .rightβ _ _ _
  have h := (right_get b x).symm.trans
    ((combine_eq _ _).trans (choose_tags _ _ d (.refl _)))
  have k : Along p (Probes.same no (tag x)) yes :=
    (Along.of (iteRight star _ _)).trans (e.ifRight _ _)
  exact (Along.of h).trans (k.ifLeft _ _)

theorem Along.inl {a b : Tm Γ A} (h : Along p a b) :
    Along p (Tm.left (B := B) a) (Tm.left b) := h.use (Tm.left (B := B) (var .vz))

theorem Along.inr {a b : Tm Γ B} (h : Along p a b) :
    Along p (Tm.right (A := A) a) (Tm.right b) := h.use (Tm.right (A := A) (var .vz))

theorem Along.tag {y : Tm Γ (.sum A B)} (h : Along p x y) :
    Along p (Guarded.tag x) (Guarded.tag y) := h.use (Guarded.tag (var .vz))

theorem Along.getLeft {y : Tm Γ (.sum A B)} (h : Along p x y) (a : Tm Γ A) :
    Along p (getL x a) (getL y a) := by
  have d := h.use (getL (var .vz) a.wk)
  simp only [fill,getL,Tm.sub,wk_sub,wk_cons,sub_ids,Sub.up,Sub.cons] at d
  exact d

theorem Along.getRight {y : Tm Γ (.sum A B)} (h : Along p x y) (b : Tm Γ B) :
    Along p (getR x b) (getR y b) := by
  have d := h.use (getR (var .vz) b.wk)
  simp only [fill,getR,Tm.sub,wk_sub,wk_cons,sub_ids,Sub.up,Sub.cons] at d
  exact d

theorem Along.payloadL {y : Tm Γ (.sum A B)} (h : Along p x y)
    (d : Along p (Guarded.tag x) yes) (a b : Tm Γ A) :
    Along p (getL x a) (getL y b) := by
  have e : Along p (Tm.left (B := B) (getL x a)) y := (d.asLeft a).trans h
  exact (Along.of (Conv.leftβ (getL x a) (var .vz) (b.wk (B := B))).symm).trans
    (e.getLeft b)

theorem Along.payloadR {y : Tm Γ (.sum A B)} (h : Along p x y)
    (d : Along p (Guarded.tag x) no) (a b : Tm Γ B) :
    Along p (getR x a) (getR y b) := by
  have e : Along p (Tm.right (A := A) (getR x a)) y := (d.asRight a).trans h
  exact (Along.of (Conv.rightβ (getR x a) (b.wk (B := A)) (var .vz)).symm).trans
    (e.getRight b)

end P15.Tracking
