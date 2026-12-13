import P15.BlockTests
import P15.LongForms

/-! Long forms equipped with a rank bound. An application uses
    one lower rank for the argument. Its head stays at the current
    rank, so adding arguments does not charge extra levels. -/
namespace P15.Diagrams
open Tm SyntaxRel LongForms

inductive Ranked : Nat → Bool → ∀ {Γ A}, Tm Γ A → Type where
  | head {n} (x : Var Γ A) (a : Simple A) : Ranked n true (var x)
  | arg {n} {f : Tm Γ (.arr A B)} {x : Tm Γ A} :
      Ranked (n+1) true f → Ranked n false x → Ranked (n+1) true (app f x)
  | point {n} {x : Tm Γ Z} : Ranked n true x → Ranked n false x
  | yes {n} : Ranked n false (yes (Γ := Γ))
  | no {n} : Ranked n false (no (Γ := Γ))
  | test {n} {p : Tm Γ two} {s t : Tm Γ A} : A = Z ∨ A = two →
      Ranked n true p → Ranked n false s → Ranked n false t → Ranked n false (iteTm p s t)
  | abs {n} {b : Tm (A :: Γ) B} : Simple A → Ranked n false b → Ranked n false (lam b)

variable {Γ Δ : Cx} {A B : Ty} {s : Tm Γ A} {b : Bool} {n : Nat} {S T : World}

theorem rank_exists (a : Form b s) : ∃ m, ∀ n, m ≤ n → Nonempty (Ranked n b s) := by
  induction a with
  | head x t => exact ⟨0,fun _ _ => ⟨.head x t⟩⟩
  | yes => exact ⟨0,fun _ _ => ⟨.yes⟩⟩
  | no => exact ⟨0,fun _ _ => ⟨.no⟩⟩
  | point _ i =>
    obtain ⟨m,h⟩ := i
    refine ⟨m,?_⟩
    intro n e
    obtain ⟨r⟩ := h n e
    exact ⟨.point r⟩
  | abs t _ i =>
    obtain ⟨m,h⟩ := i
    refine ⟨m,?_⟩
    intro n e
    obtain ⟨r⟩ := h n e
    exact ⟨.abs t r⟩
  | arg _ _ i j =>
    obtain ⟨m,h⟩ := i
    obtain ⟨k,g⟩ := j
    refine ⟨max m (k+1),?_⟩
    intro n e
    obtain ⟨u,v⟩ := Nat.max_le.mp e
    cases n with
    | zero => cases v
    | succ n =>
      obtain ⟨x⟩ := h _ u
      obtain ⟨y⟩ := g n (Nat.le_of_succ_le_succ v)
      exact ⟨.arg x y⟩
  | test t _ _ _ i j k =>
    obtain ⟨m,h⟩ := i
    obtain ⟨r,g⟩ := j
    obtain ⟨l,a⟩ := k
    refine ⟨max m (max r l),?_⟩
    intro n e
    obtain ⟨u,v⟩ := Nat.max_le.mp e
    obtain ⟨w,z⟩ := Nat.max_le.mp v
    obtain ⟨p⟩ := h _ u
    obtain ⟨x⟩ := g _ w
    obtain ⟨y⟩ := a _ z
    exact ⟨.test t p x y⟩

theorem Ranked.form (a : Ranked n b s) : Form b s := by
  induction a with
  | head x t => exact .head x t
  | arg _ _ i j => exact .arg i j
  | point _ i => exact .point i
  | yes => exact .yes
  | no => exact .no
  | test t _ _ _ i j k => exact .test t i j k
  | abs t _ i => exact .abs t i

def Ranked.raise {Γ : Cx} {A : Ty} {s : Tm Γ A} {b : Bool} {n : Nat}
    (a : Ranked n b s) : Ranked (n+1) b s :=
  match a with
  | .head x t => .head x t
  | .arg i j => .arg i.raise j.raise
  | .point i => .point i.raise
  | .yes => .yes
  | .no => .no
  | .test t i j k => .test t i.raise j.raise k.raise
  | .abs t i => .abs t i.raise

abbrev Env (Γ : Cx) (S : World) := ∀ ⦃A⦄, Var Γ A → Typed S A

def Env.push (e : Env Γ S) (A : Ty) : Env (A :: Γ) (S.add (oneName A))
  | _, .vz => ⟨.inr (),rfl⟩
  | _, .vs x => (named _).up (old S (oneName A)) (e x)

def Env.map (e : Env Γ S) (f : Map S T) : Env Γ T :=
  fun _ x => (named _).up f (e x)

theorem Env.push_map (e : Env Γ S) (f : Map S T) (A : Ty) :
    (e.map f).push A = (e.push A).map (f.add (oneName A)) := by
  funext B x
  cases x <;> rfl

def prior : Nat → Ty → Family
  | 0 => bottom
  | n+1 => table (keys n)

abbrev Tail (n : Nat) (S : World) (C A : Ty) := (inputs (prior n) C A).Obj S

def Answer (n : Nat) (S : World) (A : Ty) : Bool → Type
  | true => ∀ C, Tail n S C A → (keys n C).Obj S
  | false => (table (keys n) A).Obj S

def pack (n : Nat) (x : Typed S A) (C : Ty) : Tail n S C A → (keys n C).Obj S := by
  cases n <;> exact fun t => ⟨A,x,t⟩

def cut (d : Diagram (n+1) S) : Diagram n S := d ∘ (step n two).app S

def Ranked.read {Γ : Cx} {A : Ty} {s : Tm Γ A} {b : Bool} {n : Nat} {S : World}
    (a : Ranked n b s) (e : Env Γ S) (d : Diagram n S) : Answer n S A b :=
  match a with
  | .head x _ => pack _ (e x)
  | .arg i j => fun C t => i.read e d C (j.read e (cut d),t)
  | .point i => i.read e d Z ()
  | .yes => true
  | .no => false
  | .test _ i j k => if d (i.read e d two ()) then j.read e d else k.read e d
  | .abs _ i => fun v => i.read (e.push _) (attach _ _ _ d v)

def Along (n : Nat) (f : Map S T) (A : Ty) : (b : Bool) → Answer n S A b → Answer n T A b → Prop
  | true, x, y => ∀ C t, (keys n C).up f (x C t) = y C ((inputs (prior n) C A).up f t)
  | false, x, y => (table (keys n) A).up f x = y

theorem cut_map (f : Map S T) (d : Diagram (n+1) T) :
    cut (d ∘ (keys (n+1) two).up f) = cut d ∘ (keys n two).up f :=
  funext (fun x => congrArg d ((step n two).natural f x).symm)

theorem Ranked.read_map (a : Ranked n b s) (f : Map S T) (e : Env Γ S) (d : Diagram n T) :
    Along n f A b (a.read e (d ∘ (keys n two).up f)) (a.read (e.map f) d) := by
  induction a generalizing S T with
  | @head _ _ n x _ =>
    intro C t
    cases n <;> rfl
  | @arg _ _ _ n _ _ i j u v =>
    intro C t
    let d' := d ∘ (keys (n+1) two).up f
    have a := v f e (cut d)
    rw [Along,← cut_map] at a
    have h := u f e d C (j.read e (cut d'),t)
    change _ = i.read (e.map f) d C
      ((table (keys n) _).up f (j.read e (cut d')),_) at h
    dsimp only [d'] at h
    rw [a] at h
    exact h
  | @point _ n _ i u =>
    exact u f e d Z ()
  | yes | no => rfl
  | @test _ _ n _ _ _ _ i j k u v w =>
    let d' := d ∘ (keys n two).up f
    have h : d' (i.read e d' two ()) = d (i.read (e.map f) d two ()) :=
      congrArg d (u f e d two ())
    rw [Along,read,read]
    dsimp only [d'] at h
    rw [h]
    split
    · exact v f e d
    · exact w f e d
  | @abs A _ B n _ _ i u =>
    let X := oneName A
    let F := keys n two
    funext w
    have h := u (f.add X) (e.push A) (attach F T X d w)
    rw [Along,attach_natural,← Env.push_map] at h
    exact h

def priorMap : ∀ n A, Link (prior n A) (prior (n+1) A)
  | 0, _ => Link.empty _
  | n+1, A => tableMap (step n) A

def Higher (n : Nat) (S : World) (A : Ty) :
    (b : Bool) → Answer n S A b → Answer (n+1) S A b → Prop
  | true, x, y => ∀ C t, (step n C).app S (x C t) =
      y C ((inputMap (priorMap n) C A).app S t)
  | false, x, y => (tableMap (step n) A).app S x = y

theorem Ranked.read_raise (a : Ranked n b s) (e : Env Γ S) (d : Diagram (n+1) S) :
    Higher n S A b (a.read e (cut d)) (a.raise.read e d) := by
  induction a generalizing S with
  | @head _ _ n x _ =>
    intro C t
    cases n <;> rfl
  | @arg _ _ _ n _ _ i j u v =>
    intro C t
    have h := u e d C (j.read e (cut (cut d)),t)
    have w := v e (cut d)
    rw [Higher] at w
    change _ = i.raise.read e d C
      ((tableMap (step n) _).app S (j.read e (cut (cut d))),_) at h
    rw [w] at h
    exact h
  | point _ u => exact u e d Z ()
  | yes | no => rfl
  | @test _ _ n _ _ _ _ i j k u v w =>
    have h : (cut d) (i.read e (cut d) two ()) = d (i.raise.read e d two ()) :=
      congrArg d (u e d two ())
    rw [Higher,read,raise,read,h]
    split
    · exact v e d
    · exact w e d
  | @abs A _ B n _ _ i u =>
    let X := oneName A
    funext w
    have h := u (e.push A) (attach (keys (n+1) two) S X d w)
    rw [Higher,cut,Link.attach] at h
    exact h

end P15.Diagrams
