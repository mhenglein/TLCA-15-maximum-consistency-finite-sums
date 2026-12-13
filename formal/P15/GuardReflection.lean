import P15.DiagramCover

/-! A guard that realizes a diagram turns equality of tables
    into a beta-eta equation in the original context. -/
namespace P15.Diagrams
open Tm SyntaxRel LongForms
open Tracking (Below)
variable {Γ Δ : Cx} {S : World} {A B : Ty} {n : Nat}
variable {e : Env Γ S} {d : Diagram n S} {p : Tm Γ two} {s t : Tm Γ A}

def pre (e : Env Δ S) (ρ : Ren Γ Δ) : Env Γ S := fun _ x => e (ρ x)

theorem Ranked.rename {b} (i : Ranked n b s) (ρ : Ren Γ Δ) :
    ∃ j : Ranked n b (s.ren ρ), ∀ {S} (e : Env Δ S) d, j.read e d = i.read (pre e ρ) d := by
  induction i generalizing Δ with
  | head x a => exact ⟨.head (ρ x) a,fun _ _ => rfl⟩
  | arg _ _ f g =>
    obtain ⟨i,u⟩ := f ρ
    obtain ⟨j,v⟩ := g ρ
    exact ⟨.arg i j,by intro S e d; simp only [read,u,v]; rfl⟩
  | point _ f =>
    obtain ⟨i,u⟩ := f ρ
    exact ⟨.point i,by intro S e d; simp only [read,u]; rfl⟩
  | yes => exact ⟨.yes,fun _ _ => rfl⟩
  | no => exact ⟨.no,fun _ _ => rfl⟩
  | test a _ _ _ f g h =>
    obtain ⟨i,u⟩ := f ρ
    obtain ⟨j,v⟩ := g ρ
    obtain ⟨k,w⟩ := h ρ
    rw [ite_ren]
    exact ⟨.test a i j k,by intro S e d; simp only [read,u,v,w]⟩
  | @abs A Γ B _ _ a _ f =>
    obtain ⟨i,u⟩ := f (ρ.up A)
    refine ⟨.abs a i,?_⟩
    intro S e d
    have m : pre (e.push A) (ρ.up A) = (pre e ρ).push A := by
      funext T x
      cases x <;> rfl
    simp only [read,u,m]
    rfl

theorem Realizes.old_calls {d' : Diagram n (S.add (oneName A))} {q : Tm (A :: Γ) two}
    (r : Realizes (e.push A) d' q) {z : Tm Γ two} (i : Ranked n true z) :
    let a := d' ∘ (keys n two).up (old S (oneName A))
    Tracking.Along q z.wk (tagOf (a (i.read e a two ()))) := by
  obtain ⟨j,h⟩ := i.rename (Δ := A :: Γ) (fun _ x => .vs x)
  have g := r j
  rw [h] at g
  have k := i.read_map (old S (oneName A)) e d' two ()
  dsimp only [Function.comp_apply]
  rw [k]
  exact g

theorem Realizes.agree (w : Naming e) (r : Realizes e d p)
    {q : Tm (A :: Γ) two} {D : Diagram n (S.add (oneName A))}
    (b : Below q p.wk) (u : Realizes (e.push A) D q) :
    D ∘ (keys n two).up (old S (oneName A)) = d ∨ Tracking.Along q yes no := by
  let f := (keys n two).list S
  letI := (f.arr Coordinates.bool).eq
  let a := D ∘ (keys n two).up (old S (oneName A))
  by_cases h : a = d
  · exact .inl h
  obtain ⟨k,m⟩ := differ f Coordinates.bool _ _ h
  obtain ⟨z,i,g⟩ := uniform n w.onto w.simple two (.inr rfl) () k
  have q₀ := r i
  have q₁ := u.old_calls i
  dsimp only at q₁
  rw [g] at q₀ q₁
  have q₂ : Tracking.Along q z.wk (tagOf (d k)) := by
    have x := q₀.wk.restrict b
    have g' : (tagOf (Γ := Γ) (d k)).wk (B := A) = tagOf (d k) := by cases d k <;> rfl
    rw [g'] at x
    exact x
  exact .inr (conflict m (q₁.symm.trans q₂) yes no)

def Leaf (e : Env Γ S) (d : Diagram n S) (p : Tm Γ two) :
    (A : Ty) → Tm Γ A → (b : Bool) → Answer n S A b → Prop
  | .sum .one .one, z, false, x => Tracking.Along p z (tagOf x)
  | .atom 0, z, false, x =>
      ∃ (u : Tm Γ Z) (j : Ranked n true u), Tracking.Along p z u ∧ j.read e d Z () = x
  | _, _, _, _ => True

theorem Leaf.back {x} (b : A = Z ∨ A = two)
    (h : Leaf e d p A t false x) (a : Tracking.Along p s t) : Leaf e d p A s false x := by
  rcases b with rfl | rfl
  · obtain ⟨u,j,k,g⟩ := h
    exact ⟨u,j,a.trans k,g⟩
  · exact a.trans h

theorem leaf {b} (i : Ranked n b s) (r : Realizes e d p) : Leaf e d p A s b (i.read e d) := by
  induction i generalizing S with
  | head | arg => unfold Leaf; simp
  | point a => exact ⟨_,a,.refl _,rfl⟩
  | yes | no => exact Tracking.Along.refl _
  | test m a j k _ v u =>
    have h := r a
    rw [Ranked.read]
    cases g : d (a.read e d two ()) <;> rw [g] at h
    · exact (u r).back m (h.ifRight _ _)
    · exact (v r).back m (h.ifLeft _ _)
  | abs => exact True.intro

theorem Ranked.simple {b} (i : Ranked n b s) : Simple A := by
  induction i with
  | head _ a => exact a
  | arg _ _ u _ => cases u with | arr _ h => exact h
  | point => exact .point
  | yes | no => exact .tag
  | test _ _ _ _ _ h _ => exact h
  | abs a _ h => exact .arr a h

def LowerAt (n : Nat) := ∀ {Γ : Cx} {S : World} {e : Env Γ S}, Naming e →
  ∀ {d : Diagram n S} {p}, Realizes e d p → Lower e d p

theorem reflect_type (cover : CoverAll n) (low : LowerAt n)
    (w : Naming e) (r : Realizes e d p) (a : Simple A)
    (i : Ranked n false s) (j : Ranked n false t) (h : i.read e d = j.read e d) :
    Tracking.Along p s t := by
  induction a generalizing Γ S with
  | tag =>
    have v : Tracking.Along p s (tagOf (i.read e d)) := leaf i r
    rw [h] at v
    exact v.trans (Tracking.Along.symm (leaf j r))
  | point =>
    obtain ⟨u,k,c,g⟩ := leaf i r
    obtain ⟨v,l,b,f⟩ := leaf j r
    have m := same_call w.faithful (low w r) (.inl rfl) k l () (g.trans (h.trans f.symm))
    exact c.trans (m.trans b.symm)
  | @arr A B a _ _ ih =>
    cases i with
    | test m => rcases m with m|m <;> cases m
    | abs _ i =>
      cases j with
      | test m => rcases m with m|m <;> cases m
      | abs _ j =>
        apply Tracking.Along.abs
        apply cover (w.push a)
        intro q D b u
        rcases r.agree w b u with v|v
        · apply ih (w.push a) u i j
          have g := congrFun h (free (keys n two) S (oneName A) D)
          have k := recover (keys n two) S (oneName A) D
          rw [v] at k
          simp only [Ranked.read,k] at g
          exact g
        · exact v.impossible _ _

theorem reflect_rank (cover : CoverAll n) (low : LowerAt n) : Sound n := by
  intro Γ S e w d p r A s t i j h
  exact reflect_type cover low w r i.simple i j h

theorem cover_sound (n : Nat) : CoverAll n ∧ Sound n := by
  induction n with
  | zero =>
    exact ⟨cover_zero,reflect_rank cover_zero (by intro Γ S e _ d p _; exact lower_zero)⟩
  | succ n ih =>
    have c : CoverAll (n+1) := cover_succ ih.1 ih.2
    exact ⟨c,reflect_rank c (by intro Γ S e w d p r; exact lower_succ ih.2 w r.down)⟩

theorem reflect_all (w : Naming e) (i : Ranked n false s) (j : Ranked n false t)
    (h : ∀ d, i.read e d = j.read e d) : BetaEta s t := by
  obtain ⟨c,r⟩ := cover_sound n
  apply Tracking.Along.finish
  apply c w
  exact fun _ d _ a => r w a i j (h d)

end P15.Diagrams
