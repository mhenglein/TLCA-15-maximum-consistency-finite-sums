import P15.GuardedLift
import P15.BranchInstances

/-! A type is handled if there is a term of that type, or if adding
    one forces the guard to be left. First obtain the proof with the
    extra variable, then reuse the proof itself in the second case. -/
namespace P15.Guarded
open Tm Support SyntaxRel
variable {Ω Γ Δ : Cx} {c : Tm Ω two} {A B : Ty} {i : Nat}

def Handled (c : Tm Ω two) (A : Ty) := Nonempty (Tm Ω A) ∨ Kills c A

theorem Handled.sub (h : Handled c A) (σ : Sub Ω Δ) : Handled (c.sub σ) A := by
  rcases h with ⟨⟨x⟩⟩ | e
  · exact .inl ⟨x.sub σ⟩
  · apply Or.inr
    have d := e.force (σ.comp .shift) (var .vz)
    rw [← sub_sub,shift_eq] at d
    exact d

theorem explore (xs : List Ty) (c : Tm Ω two)
    (k : ∀ Δ (σ : Sub Ω Δ), (∀ A ∈ xs, Handled (c.sub σ) A) → BetaEta (c.sub σ) yes) :
    BetaEta c yes := by
  induction xs with
  | nil =>
    have p := k Ω .ids (fun _ h => by cases h)
    rw [sub_ids] at p
    exact p
  | cons A xs ih =>
    apply ih
    intro Δ σ p
    have h : Kills (c.sub σ) A := by
      have d := k (A :: Δ) (σ.comp .shift) (by
        intro B e
        rcases List.mem_cons.mp e with rfl | a
        · exact .inl ⟨var .vz⟩
        · rw [← sub_sub]
          exact (p B a).sub .shift)
      rw [← sub_sub,shift_eq] at d
      exact d
    apply k Δ σ
    intro B e
    rcases List.mem_cons.mp e with rfl | a
    · exact .inr h
    · exact p B a

def parts : Ty → List Ty
  | .prod A B | .sum A B | .arr A B => A :: B :: (parts A ++ parts B)
  | _ => []

abbrev single : Assignment := fun _ => .one

def expand (m : Model Ω single) : Assignment := fun i =>
  if m.M i = .one then addPoint i else .zero

theorem shape (m : Model Ω single) : Allowed addPoint (expand m) := by
  intro i
  unfold expand
  split
  · exact .inl rfl
  · exact .inr rfl

def signsAt (m : Model Ω single) :
    (A : Ty) → Signed Γ (A.inst (expand m)) (D (A.inst m.M))
  | .atom i => by
    simp only [Ty.inst,expand]
    split
    · rename_i e
      rw [e]
      exact .inl (left star,())
    · rename_i e
      rw [(m.allowed i).resolve_left e]
      exact .inr (lam (var .vz),fun x => x)
  | .one => .inl (star,())
  | .zero => .inr (lam (var .vz),fun x => x)
  | .prod A B => both (signsAt m A) (signsAt m B)
  | .sum A B => either (signsAt m A) (signsAt m B)
  | .arr A B => implies (signsAt m A) (signsAt m B)

def defaultAt (m : Model Ω single) (x : Tm Ω A) : Tm Ω (A.inst (expand m)) :=
  match signsAt (Γ := Ω) m A with
  | .inl (t,_) => t
  | .inr (_,h) => Empty.elim (h ((x.inst m.M).eval m.env))

def atomRel (i : Nat) (T : Ty) : Pairing (.atom i) T :=
  if h : T = addPoint i then
    fun Δ x y => BetaEta (right x : Tm Δ (addPoint i)) (cast (congrArg (Tm Δ) h) y)
  else fun _ _ _ => False

def rel (m : Model Ω single) : Family (expand m) := fun i => atomRel i (expand m i)

def pointed (c : Tm Ω two) (x : Tm Ω (.atom i)) :
    Lift c Ω (atomRel i (addPoint i)) where
  enc := right (var .vz)
  dec := split (var .vz) x.wk.wk (var .vz)
  up := by
    intro Δ σ a
    apply Close.of
    intro Γ τ
    simp only [atomRel, ↓reduceDIte]
    exact .refl _
  down := by
    intro Δ σ a b h
    simp only [atomRel, ↓reduceDIte] at h
    apply EqAt.of
    refine Conv.trans ?_ (change_input _ h σ)
    let τ : Sub (addPoint i :: Ω) Δ := .cons (right a) σ
    exact (Conv.rightβ a (x.wk.wk.sub (τ.up .one)) (var .vz)).symm

theorem liveLift (c : Tm Ω two) (m : Model Ω single) (x : Tm Ω A)
    (h : ∀ B ∈ parts A, Handled c B) :
    Nonempty (Lift c Ω (values c (rel m) A)) := by
  induction A with
  | zero => exact ⟨liftType _ _ _ (fun _ e => False.elim (by cases e))⟩
  | one => exact ⟨liftType _ _ _ (fun _ e => False.elim (by cases e))⟩
  | atom i =>
    change Nonempty (Lift c Ω (atomRel i (expand m i)))
    have e : expand m i = addPoint i := if_pos (keeps_names m i x)
    rw [e]
    exact ⟨pointed c x⟩
  | prod A B a b =>
    simp only [parts,List.mem_cons,List.mem_append] at h
    obtain ⟨l⟩ := a x.fst (fun T e => h T (.inr (.inr (.inl e))))
    obtain ⟨r⟩ := b x.snd (fun T e => h T (.inr (.inr (.inr e))))
    exact ⟨liftProd l r⟩
  | arr A B a b =>
    simp only [parts,List.mem_cons,List.mem_append] at h
    rcases h A (.inl rfl) with ⟨⟨y⟩⟩ | p
    · obtain ⟨l⟩ := a y (fun T e => h T (.inr (.inr (.inl e))))
      obtain ⟨r⟩ := b (app x y) (fun T e => h T (.inr (.inr (.inr e))))
      exact ⟨liftArr l r⟩
    · exact ⟨ignoredDomain p x (defaultAt m x)⟩
  | sum A B a b =>
    simp only [parts,List.mem_cons,List.mem_append] at h
    have l : Nonempty (Side c (rel m) Ω (inLeft A B)) := by
      rcases h A (.inl rfl) with ⟨⟨y⟩⟩ | p
      · obtain ⟨d⟩ := a y (fun T e => h T (.inr (.inr (.inl e))))
        exact ⟨Side.left d B⟩
      · exact ⟨Side.ignored _ p x (defaultAt m x)⟩
    have r : Nonempty (Side c (rel m) Ω (inRight A B)) := by
      rcases h B (.inr (.inl rfl)) with ⟨⟨y⟩⟩ | p
      · obtain ⟨d⟩ := b y (fun T e => h T (.inr (.inr (.inr e))))
        exact ⟨Side.right A d⟩
      · exact ⟨Side.ignored _ p x (defaultAt m x)⟩
    obtain ⟨u⟩ := l
    obtain ⟨v⟩ := r
    exact ⟨bySides u v⟩

end P15.Guarded
