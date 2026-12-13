import P15.Network
import P15.Accepting

/-! Restrict a universal assignment along a rank link, extend it
    over a whole block of parameters, and embed the initial diagram. -/
namespace P15.Diagrams
variable {S U T : World} {F G : Family} {k m n : Nat} {A B : Ty} {Γ : Cx}
variable {d : Bits F U}

theorem Small.mono (h : Small S m) (p : m ≤ k) : Small S k := by
  obtain ⟨n,b,u⟩ := h
  exact ⟨n,Nat.le_trans b p,u⟩

theorem Small.add (h : Small S m) (A : Ty) : Small (S.add (oneName A)) (m+1) := by
  obtain ⟨n,b,xs,i,o⟩ := h
  let ys : Fin (n+1) → (S.add (oneName A)).Name :=
    Fin.cases (.inr ()) (fun j => .inl (xs j))
  refine ⟨n+1,Nat.succ_le_succ b,ys,?_,?_⟩
  · intro x y e
    cases x using Fin.cases <;> cases y using Fin.cases
    · rfl
    · cases e
    · cases e
    · exact congrArg Fin.succ (i (Sum.inl.inj e))
  · rintro (x|⟨⟩)
    · obtain ⟨j,rfl⟩ := o x
      exact ⟨j.succ,rfl⟩
    · exact ⟨0,rfl⟩

theorem names_small (Γ : Cx) : Small (namesOf Γ) Γ.length := by
  induction Γ with
  | nil => exact ⟨0,Nat.le_refl _,Fin.elim0,fun i => Fin.elim0 i,fun x => nomatch x⟩
  | cons A Γ ih => exact ih.add A

theorem Universal.down (h : Universal F T k d) (p : Link G F) :
    Universal G T k (d ∘ p.app U) := by
  intro S sm f a r c
  let j := old S (oneName (T.ty a))
  have b : r ∘ G.up j = (d ∘ F.up f) ∘ p.app S := by
    rw [c]
    funext x
    exact congrArg d (p.natural f x)
  obtain ⟨w,t,y⟩ := join_bits (G.list _) (F.list _) (F.list _)
    (p.inj _) (F.inj j) (p.common j) r (d ∘ F.up f) b
  obtain ⟨g,u,z⟩ := h sm f a w y
  refine ⟨g,u,?_⟩
  funext x
  exact (congrArg d (p.natural g x)).trans ((congrFun z _).trans (congrFun t x))

abbrev Offers (T : World) (A : Ty) := ∃ a, T.ty a = A

theorem Universal.step (h : Universal F T k d) (sm : Small S k) (f : Map S U)
    (a : Offers T A) (r : Bits F (S.add (oneName A)))
    (ok : r ∘ F.up (old S (oneName A)) = d ∘ F.up f) :
    ∃ g : Map (S.add (oneName A)) U,
      (old S (oneName A)).seq g = f ∧ d ∘ F.up g = r := by
  obtain ⟨t,rfl⟩ := a
  exact h sm f t r ok

def arity : Ty → Nat
  | .arr _ B => arity B + 1
  | _ => 0

def Domains (T : World) : Ty → Prop
  | .arr A B => Offers T A ∧ Domains T B
  | _ => True

theorem Universal.block (h : Universal F T k d) (sm : Small S m)
    (f : Map S U) (a : Domains T A) (size : m + arity A ≤ k+1)
    (r : Bits F (finish S A)) (ok : r ∘ F.up (embed S A) = d ∘ F.up f) :
    ∃ g : Map (finish S A) U, (embed S A).seq g = f ∧ d ∘ F.up g = r := by
  induction A generalizing m S with
  | arr A B _ ih =>
    rw [arity] at size
    let j := embed (S.add (oneName A)) B
    have c : (r ∘ F.up j) ∘ F.up (old S (oneName A)) = d ∘ F.up f := by
      rw [← ok,embed]
      funext x
      exact congrArg r (F.seq _ _ x).symm
    obtain ⟨t,l,b⟩ := h.step (sm.mono (by omega)) f a.1 _ c
    obtain ⟨g,y,z⟩ := ih (sm.add A) t a.2 (by omega) r b.symm
    refine ⟨g,?_,z⟩
    rw [embed]
    exact (congrArg (fun i => (old S (oneName A)).seq i) y).trans l
  | _ =>
    refine ⟨f,rfl,?_⟩
    exact ok.symm.trans (funext (fun x => congrArg r (F.id x)))

theorem Universal.start {d : Diagram n U} (h : Universal (keys n two) T k d)
    (types : ∀ A ∈ Γ, Offers T A) (size : Γ.length ≤ k+1)
    (r : Diagram n (namesOf Γ)) : ∃ f : Map (namesOf Γ) U, d ∘ (keys n two).up f = r := by
  induction Γ with
  | nil =>
    refine ⟨⟨(fun x => nomatch x),(fun x => nomatch x),(fun x => nomatch x)⟩,?_⟩
    funext x
    cases n <;> obtain ⟨_,⟨v,_⟩,_⟩ := x <;> exact nomatch (show Empty from v)
  | cons A Γ ih =>
    rw [List.length_cons] at size
    let j := old (namesOf Γ) (oneName A)
    obtain ⟨f,c⟩ := ih (fun _ l => types _ (List.mem_cons_of_mem A l)) (by omega)
      (r ∘ (keys n two).up j)
    obtain ⟨g,_,v⟩ := h.step ((names_small Γ).mono (by omega))
      f (types A List.mem_cons_self) r c.symm
    exact ⟨g,v⟩

end P15.Diagrams
