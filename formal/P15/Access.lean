import P15.Fundamental

/-! An access starts at a variable. A projection out of a sum uses
    an arbitrary default, but only along a path selecting that side. -/
namespace P15.Tracking
open Tm Guarded
variable {Γ Δ : Cx} {A B : Ty} {F P : Local} {s t : Tm Γ A}
variable {p : Tm Γ two} {ρ : Ren Γ Δ} {q : Tm Δ two}

inductive Access (P : Local) : Local where
  | start {Γ : Cx} {A : Ty} {p : Tm Γ two} (x : Var Γ A) : Access P p (var x)
  | fst {Γ : Cx} {A B : Ty} {p : Tm Γ two} {x : Tm Γ (.prod A B)} :
      Access P p x → Access P p x.fst
  | snd {Γ : Cx} {A B : Ty} {p : Tm Γ two} {x : Tm Γ (.prod A B)} :
      Access P p x → Access P p x.snd
  | call {Γ : Cx} {A B : Ty} {p : Tm Γ two} {f : Tm Γ (.arr A B)} {x : Tm Γ A} :
      Access P p f → P p x → Access P p (app f x)
  | getL {Γ : Cx} {A B : Ty} {p : Tm Γ two} {x : Tm Γ (.sum A B)} (a : Tm Γ A) :
      Access P p x → Along p (tag x) yes → Access P p (Guarded.getL x a)
  | getR {Γ : Cx} {A B : Ty} {p : Tm Γ two} {x : Tm Γ (.sum A B)} (b : Tm Γ B) :
      Access P p x → Along p (tag x) no → Access P p (Guarded.getR x b)

def Stable (P : Local) :=
  ∀ ⦃Γ Δ : Cx⦄ ⦃p : Tm Γ two⦄ ⦃ρ : Ren Γ Δ⦄ ⦃q : Tm Δ two⦄ ⦃A⦄ ⦃s : Tm Γ A⦄,
    Next p ρ q → P p s → P q (s.ren ρ)

theorem Access.move (h : Access P p s) (k : Stable P) (d : Next p ρ q) :
    Access P q (s.ren ρ) := by
  induction h generalizing Δ with
  | start => exact .start _
  | fst _ i => exact .fst (i d)
  | snd _ i => exact .snd (i d)
  | call _ g i => exact .call (i d) (k d g)
  | getL _ _ e i => rw [getL_ren]; exact .getL _ (i d) (d.equation e)
  | getR _ _ e i => rw [getR_ren]; exact .getR _ (i d) (d.equation e)

abbrev AnyArg : Local := fun _ _ _ _ => True

inductive Cover : Local where
  | stop {Γ : Cx} {A : Ty} {p : Tm Γ two} {s : Tm Γ A} : Along p yes no → Cover p s
  | hit {Γ : Cx} {A : Ty} {p : Tm Γ two} {s t : Tm Γ A} :
      Along p s t → Access AnyArg p t → Cover p s
  | sides {Γ : Cx} {A B C : Ty} {p : Tm Γ two} {s : Tm Γ A} (x : Tm Γ (.sum B C)) :
      Cover (onL p x) s.wk → Cover (onR p x) s.wk → Cover p s

theorem Cover.move (d : Next p ρ q) (h : Cover p s) : Cover q (s.ren ρ) := by
  induction h generalizing Δ with
  | stop e => exact .stop (d.equation e)
  | hit a v => exact .hit (d.equation a) (v.move (by intro; intros; trivial) d)
  | sides x _ _ i j =>
    apply Cover.sides (x.ren ρ)
    · have k := i (d.onLeft x)
      rw [wk_ren] at k
      exact k
    · have k := j (d.onRight x)
      rw [wk_ren] at k
      exact k

theorem Cover.back (e : Along p s t) (h : Cover p t) : Cover p s := by
  induction h with
  | stop a => exact .stop a
  | hit a v => exact .hit (e.trans a) v
  | sides x _ _ i j =>
    exact .sides x (i ((nextL _ _).equation e)) (j ((nextR _ _).equation e))

theorem covers : Laws Cover :=
  ⟨fun _ _ _ _ _ _ _ => Cover.move,fun _ _ _ _ _ => Cover.back,
    fun _ _ _ _ => Cover.stop,fun _ _ _ _ _ x _ => Cover.sides x⟩

theorem Access.good (v : Access AnyArg p s) : Computable Cover p s := by
  have k : Stable AnyArg := by intro; intros; trivial
  induction A generalizing Γ with
  | atom => exact Cover.hit (.refl _) v
  | zero | one => trivial
  | prod _ _ i j => exact ⟨i v.fst,j v.snd⟩
  | arr _ _ _ j => exact fun _ _ _ d _ _ => j (.call (v.move k d) trivial)
  | sum _ _ i j =>
    exact ⟨fun _ _ _ d e a => i (.getL a (v.move k d) e),
      fun _ _ _ d e b => j (.getR b (v.move k d) e)⟩

theorem coverage (p : Tm Γ two) (s : Tm Γ (.atom i)) : Cover p s :=
  evaluate covers s p (fun _ x => (Access.start x).good)

end P15.Tracking
