import P15.ChangeTypes
import P15.Fixed

/-! Replace an atom by 0 or 1 + X. Each specialization is equivalent
    to the corresponding weakened equation, even at higher types. -/
namespace P15.SyntaxRel
open Tm Support
variable {Γ Δ : Cx} {A B C : Ty} {M : Assignment} {i : Nat}

def Admits (Γ : Cx) (A B : Ty) : Prop :=
  ∃ P : Pairing A B, Nonempty (Lift (no (Γ := [])) Γ P)

theorem collect (xs : List Nat)
    (p : ∀ i ∈ xs, Admits Γ (.atom i) (M i)) :
    ∃ R : Family M, Nonempty (∀ i ∈ xs, Lift (no (Γ := [])) Γ (R i)) := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ _ _ => False, ⟨fun _ h => False.elim (by cases h)⟩⟩
  | cons i xs ih =>
    obtain ⟨R,⟨h⟩⟩ := ih (fun j e => p j (List.mem_cons_of_mem i e))
    obtain ⟨P,⟨a⟩⟩ := p i List.mem_cons_self
    let S : Family M := fun j => if e : j = i then e.symm ▸ P else R j
    refine ⟨S,⟨?_⟩⟩
    intro j e
    unfold S
    split
    · subst j; exact a
    · rename_i d
      exact h j ((List.mem_cons.mp e).resolve_left d)

theorem reflect_at {s t : Tm Γ A} (σ : Sub Γ Δ)
    (h : ∀ i ∈ Γ.flatMap names ++ names A, Admits Δ (.atom i) (M i))
    (p : BetaEta (s.inst M) (t.inst M)) : BetaEta (s.sub σ) (t.sub σ) := by
  obtain ⟨R,⟨d⟩⟩ := collect _ h
  exact reflect R σ d p

/-- An injection usable everywhere, with a left inverse that may refer
    to the parameters in Γ. -/
structure Embed (Γ : Cx) (A B : Ty) where
  put : Op A B
  get : Tm (B :: Γ) A
  back : ∀ ⦃Δ⦄ (σ : Sub Γ Δ) (x : Tm Δ A), BetaEta x (run get σ (put.act x))

theorem Embed.admits (p : Embed Γ A B) : Admits Γ A B := by
  refine ⟨fun _ x y => BetaEta (p.put.act x) y, ⟨⟨p.put.act (var .vz),p.get,?_,?_⟩⟩⟩
  · intro Δ σ x
    apply Close.of
    intro Θ τ
    unfold run
    rw [p.put.natural,p.put.natural]
    exact .refl _
  · intro Δ σ x y h
    exact .of ((p.back σ x).trans (change_input p.get h σ))

def Embed.id (Γ : Cx) (A : Ty) : Embed Γ A A :=
  ⟨⟨fun x => x,by intros; rfl⟩,var .vz,fun _ _ _ => .refl _⟩

def Embed.head (d : Tm Γ A) (B : Ty) : Embed Γ A (.sum A B) where
  put := inLeft A B
  get := split (var .vz) (var .vz) d.wk.wk
  back := by
    intro Δ σ x
    exact (Conv.leftβ x (var .vz) (d.wk.wk.sub ((Sub.cons (left x) σ).up B))).symm

def Embed.tail (p : Embed Γ A B) (d : Tm Γ A) (C : Ty) : Embed Γ A (.sum C B) where
  put := ⟨fun x => right (p.put.act x),by intros; simp only [sub,p.put.natural]⟩
  get := split (var .vz) d.wk.wk (p.get.sub (Sub.shift.up _))
  back := by
    intro Δ σ x
    refine (p.back σ x).trans (Conv.symm ?_)
    unfold run
    simp only [sub, Sub.cons, sub_sub, Sub.up_comp]
    refine (Conv.rightβ _ _ _).trans ?_
    rw [fill_up]
    exact .refl _

theorem empty_admits (n : Tm Γ (neg A)) : Admits Γ A .zero := by
  refine ⟨fun _ _ _ => False,⟨⟨app n.wk (var .vz),abort (var .vz),?_,?_⟩⟩⟩
  · intro Δ σ x
    exact Close.absurd (app (n.sub σ) x)
  · intro Δ σ x y h
    exact False.elim h

def replaceAtom (i : Nat) (A : Ty) : Assignment :=
  fun j => if j = i then A else .atom j

def addPoint (i : Nat) := Ty.sum .one (.atom i)

theorem drop {s t : Tm Γ A} (x : Tm Γ B)
    (p : BetaEta (s.wk (B := B)) t.wk) : BetaEta s t := by
  have h := betaEta_sub p (Sub.cons x .ids)
  rw [wk_cons,wk_cons,sub_ids,sub_ids] at h
  exact h

theorem specialize {s t : Tm Γ A} (M : Assignment) (x : Tm (ctx M Γ) (B.inst M))
    (p : BetaEta (s.wk (B := B)) t.wk) : BetaEta (s.inst M) (t.inst M) := by
  have h := ambiguous true M p
  rw [inst_wk,inst_wk] at h
  exact drop x h

theorem present_branch {s t : Tm Γ A} (i : Nat) :
    BetaEta (s.wk (B := .atom i)) t.wk ↔
    BetaEta (s.inst (replaceAtom i (addPoint i))) (t.inst (replaceAtom i (addPoint i))) := by
  constructor
  · apply specialize
    simp only [Ty.inst,replaceAtom,if_true]
    exact left star
  · intro p
    have h := reflect_at (Sub.shift (A := .atom i)) (s := s) (t := t) (by
      intro j _
      unfold replaceAtom
      split
      · subst j
        exact ((Embed.id _ _).tail (var .vz) .one).admits
      · exact (Embed.id _ _).admits) p
    rw [shift_eq,shift_eq] at h
    exact h

theorem absent_branch {s t : Tm Γ A} (i : Nat) :
    BetaEta (s.wk (B := neg (.atom i))) t.wk ↔
    BetaEta (s.inst (replaceAtom i .zero)) (t.inst (replaceAtom i .zero)) := by
  constructor
  · apply specialize
    simp only [Ty.inst,replaceAtom,if_true]
    exact lam (var .vz)
  · intro p
    have h := reflect_at (Sub.shift (A := neg (.atom i))) (s := s) (t := t) (by
      intro j _
      unfold replaceAtom
      split
      · subst j; exact empty_admits (var .vz)
      · exact (Embed.id _ _).admits) p
    rw [shift_eq,shift_eq] at h
    exact h

def TwoInstances : Prop :=
  ∀ ⦃Γ A⦄ (s t : Tm Γ A) (i : Nat),
    BetaEta (s.inst (replaceAtom i (addPoint i))) (t.inst (replaceAtom i (addPoint i))) →
    BetaEta (s.inst (replaceAtom i .zero)) (t.inst (replaceAtom i .zero)) → BetaEta s t

theorem atomCase_iff : AtomCase ↔ TwoInstances := by
  constructor
  · intro cut Γ A s t i p n
    exact cut s t i ((present_branch i).mpr p) ((absent_branch i).mpr n)
  · intro cut Γ A s t i p n
    exact cut s t i ((present_branch i).mp p) ((absent_branch i).mp n)

end P15.SyntaxRel
