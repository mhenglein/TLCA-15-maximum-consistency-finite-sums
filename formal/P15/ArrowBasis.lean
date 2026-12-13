import P15.SingleAtom
import P15.LocalRetract

/-! Fixed reflection requires only arrow types over one pointed
    atom and the two-element type at the interface. -/
namespace P15.SyntaxRel
open Tm Support

/-- The two base types are Z and 1+1. -/
inductive Simple : Ty → Prop where
  | point : Simple Z
  | tag : Simple two
  | arr : Simple A → Simple B → Simple (.arr A B)

inductive Block : Ty → Prop where
  | leaf : Simple A → Block A
  | prod : Block A → Block B → Block (.prod A B)

variable {A B C X Y : Ty} {Γ : Cx}

def Fits (A : Ty) := ∃ B, Block B ∧ Nonempty (LocalRet [Z] A B)

theorem Block.fits (h : Block A) : Fits A := ⟨A,h,⟨LocalRet.id _ _⟩⟩

theorem Fits.before (c : Fits B) (p : LocalRet [Z] A B) : Fits A := by
  obtain ⟨C,h,⟨d⟩⟩ := c
  exact ⟨C,h,⟨p.thenRet d⟩⟩

theorem Fits.prod (a : Fits A) (b : Fits B) : Fits (.prod A B) := by
  obtain ⟨X,p,⟨d⟩⟩ := a
  obtain ⟨Y,q,⟨e⟩⟩ := b
  exact ⟨_,p.prod q,⟨d.prod e⟩⟩

def distribute (A B C : Ty) : LocalRet Γ (.arr A (.prod B C))
    (.prod (.arr A B) (.arr A C)) where
  enc := pair (lam (fst (app (var (.vs .vz)) (var .vz))))
    (lam (snd (app (var (.vs .vz)) (var .vz))))
  dec := lam (pair (app (fst (var (.vs .vz))) (var .vz))
    (app (snd (var (.vs .vz))) (var .vz)))
  back := by
    intro Δ σ f
    let u := app (f.wk (B := A)) (var .vz)
    let l := lam u.fst
    let r := lam u.snd
    change BetaEta (lam (pair (app (fst (pair l.wk r.wk)) (var .vz))
      (app (snd (pair l.wk r.wk)) (var .vz)))) f
    refine Conv.trans (lamCongr ?_) (Conv.arrη rfl _).symm
    refine Conv.trans (pairCongr ?_ ?_) (Conv.prodη rfl _).symm
    · refine ((theory true).applyBoth (.fstβ _ _) (.refl _)).trans ?_
      have k := Conv.appβ (e := true) (u.fst.under A) (var .vz)
      rw [under_fill,via_var] at k
      exact k
    · refine ((theory true).applyBoth (.sndβ _ _) (.refl _)).trans ?_
      have k := Conv.appβ (e := true) (u.snd.under A) (var .vz)
      rw [under_fill,via_var] at k
      exact k

def localize (Γ : Cx) (p : Retraction A B) : LocalRet Γ A B where
  enc := p.enc.act (var .vz)
  dec := p.dec.act (var .vz)
  back := by
    intro Δ σ x
    unfold run
    rw [p.dec.natural, p.enc.natural]
    exact p.retract x

theorem Simple.domain (a : Simple A) (b : Block B) : Fits (.arr A B) := by
  induction b with
  | leaf d => exact (Block.leaf (a.arr d)).fits
  | prod _ _ i j => exact (i.prod j).before (distribute _ _ _)

theorem Block.domain (a : Block A) (b : Block B) : Fits (.arr A B) := by
  induction a generalizing B with
  | leaf d => exact d.domain b
  | @prod X Y _ _ i j =>
    obtain ⟨C,c,⟨r⟩⟩ := j b
    exact ((i c).before ((LocalRet.id _ X).arr r)).before (localize _ (fromProd X Y B))

theorem Fits.arr (a : Fits A) (b : Fits B) : Fits (.arr A B) := by
  obtain ⟨X,p,⟨d⟩⟩ := a
  obtain ⟨Y,q,⟨e⟩⟩ := b
  exact (p.domain q).before (d.arr e)

theorem unit_fits : Fits .one := by
  refine ⟨two,.leaf .tag,⟨⟨yes,star,?_⟩⟩⟩
  intro Δ σ x
  exact (Conv.oneη rfl x).symm

def Classified (A : Ty) :=
  Nonempty (Tm [Z] (neg A)) ∨ Nonempty (Tm [Z] A) ∧ Fits A

theorem classify (h : OneName (names A)) : Classified A := by
  induction A with
  | zero => exact .inl ⟨lam (var .vz)⟩
  | one => exact .inr ⟨⟨star⟩,unit_fits⟩
  | atom i =>
    have p := h i List.mem_cons_self
    subst i
    exact .inr ⟨⟨var .vz⟩,(Block.leaf .point).fits⟩
  | prod A B i j =>
    rcases i (fun k d => h k (List.mem_append_left _ d)) with ⟨⟨n⟩⟩ | ⟨⟨a⟩,p⟩
    · exact .inl ⟨lam (app n.wk (fst (var .vz)))⟩
    rcases j (fun k d => h k (List.mem_append_right _ d)) with ⟨⟨n⟩⟩ | ⟨⟨b⟩,q⟩
    · exact .inl ⟨lam (app n.wk (snd (var .vz)))⟩
    exact .inr ⟨⟨pair a b⟩,p.prod q⟩
  | sum A B i j =>
    rcases i (fun k d => h k (List.mem_append_left _ d)) with ⟨⟨n⟩⟩ | ⟨⟨a⟩,p⟩ <;>
      rcases j (fun k d => h k (List.mem_append_right _ d)) with ⟨⟨m⟩⟩ | ⟨⟨b⟩,q⟩
    · exact .inl ⟨lam (split (var .vz) (app n.wk.wk (var .vz)) (app m.wk.wk (var .vz)))⟩
    · exact .inr ⟨⟨right b⟩,q.before (onlyRight n _)⟩
    · exact .inr ⟨⟨left a⟩,p.before (onlyLeft _ m)⟩
    · exact .inr ⟨⟨left a⟩,
        ((Block.leaf .tag).fits.prod (p.prod q)).before (withTag a b)⟩
  | arr A B i j =>
    rcases i (fun k d => h k (List.mem_append_left _ d)) with ⟨⟨n⟩⟩ | ⟨⟨a⟩,p⟩
    · exact .inr ⟨⟨lam (abort (app n.wk (var .vz)))⟩,unit_fits.before (noDomain n B)⟩
    rcases j (fun k d => h k (List.mem_append_right _ d)) with ⟨⟨m⟩⟩ | ⟨⟨b⟩,q⟩
    · exact .inl ⟨lam (app m.wk (app (var .vz) a.wk))⟩
    exact .inr ⟨⟨lam b.wk⟩,p.arr q⟩

def ArrowReflection : Prop :=
  ∀ ⦃A⦄ ⦃s t : Tm [Z] A⦄, Simple A → FiniteEq s t → BetaEta s t

theorem simple_names (p : Simple A) : OneName (names A) := by
  induction p with
  | point => simp [OneName,names]
  | tag => simp [OneName,names]
  | arr _ _ i j =>
    intro k d
    exact (List.mem_append.mp d).elim (i k) (j k)

theorem block_reflect (p : ArrowReflection) {s t : Tm [Z] A}
    (a : Block A) (h : FiniteEq s t) : BetaEta s t := by
  induction a with
  | leaf d => exact p d h
  | prod _ _ i j =>
    have u := i (s := s.fst) (t := t.fst) (finite_candidate.plug (.fst .here) h)
    have v := j (s := s.snd) (t := t.snd) (finite_candidate.plug (.snd .here) h)
    exact (Conv.prodη rfl s).trans ((pairCongr u v).trans (Conv.prodη rfl t).symm)

theorem point_of_arrow (p : ArrowReflection) : PointReflection := by
  intro A s t a h
  rcases classify a with ⟨⟨n⟩⟩ | ⟨_,B,b,⟨r⟩⟩
  · exact .zeroη rfl (app n s) _ _
  have d : FiniteEq (run r.enc .ids s) (run r.enc .ids t) := by
    apply finite_candidate.replace (finite_candidate.refl r.enc) (Sub.cons s .ids) (Sub.cons t .ids)
    intro C x
    cases x with
    | vz => exact h
    | vs => exact finite_candidate.refl _
  exact (r.back .ids s).symm.trans
    ((change_input r.dec (block_reflect p b d) .ids).trans (r.back .ids t))

theorem fixed_iff_arrow : Transfer.FixedReflection ↔ ArrowReflection :=
  fixed_iff_point.trans ⟨fun h _ _ _ a e => h (simple_names a) e, point_of_arrow⟩

theorem maximum_iff_arrow : Maximum BetaEta ↔ TwoInstances ∧ ArrowReflection := by
  rw [Transfer.maximum_iff_fixed,atomCase_iff,fixed_iff_arrow]

end P15.SyntaxRel
