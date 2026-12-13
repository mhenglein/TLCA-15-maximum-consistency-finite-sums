import P15.Conversion

namespace P15

/-- The two syntactic facts still needed for this first step. -/
def Drop : Prop := ∀ ⦃Γ A B⦄ (t : Tm Γ A) (u : Tm Γ B), t.wk.fill u = t
def Canonical : Prop := ∀ t : Tm [] two, Beta t yes ∨ Beta t no

variable {R E : Rel}

theorem Theory.collapse (d : Drop) (h : Theory R) (e : R (yes (Γ := [])) no) :
    Total R := by
  intro Γ A s t
  have both : R (yes (Γ := Γ)) no := by
    clear s t
    induction Γ with
    | nil => exact e
    | cons B Γ ih => exact h.wk (B := B) ih
  have mid := h.plug (.scrut .here s.wk t.wk) both
  have l : Beta (.split yes s.wk t.wk) s := by
    have a := Conv.leftβ (e := false) (.star : Tm Γ .one) s.wk (t.wk (B := .one))
    rw [d] at a
    exact a
  have r : Beta (.split no s.wk t.wk) t := by
    have b := Conv.rightβ (e := false) (.star : Tm Γ .one) (s.wk (B := .one)) t.wk
    rw [d] at b
    exact b
  exact h.trans (h.symm (h.contains l)) (h.trans mid (h.contains r))

theorem Candidate.reflectBool (d : Drop) (k : Canonical) (h : Candidate R)
    {p q : Tm [] two} (eq : R p q) : Beta p q := by
  rcases k p with a | a <;> rcases k q with b | b
  · exact a.trans b.symm
  · exact False.elim (h.consistent (h.collapse d
      (h.trans (h.contains a.symm) (h.trans eq (h.contains b)))))
  · exact False.elim (h.consistent (h.collapse d
      (h.trans (h.contains b.symm) (h.trans (h.symm eq) (h.contains a)))))
  · exact a.trans b.symm

/-- No eta hypothesis on the candidate. -/
theorem bridge (d : Drop) (k : Canonical) (h : Candidate R) : Included R Contextual := by
  intro Γ A s t eq M _ c
  exact h.reflectBool d k (h.plug c (h.types M eq))

theorem maximum_of_contextual (d : Drop) (k : Canonical)
    (member : Candidate E) (reflect : Included Contextual E) : Maximum E :=
  ⟨member, fun _ h _ _ _ _ eq => reflect (bridge d k h eq)⟩

end P15
