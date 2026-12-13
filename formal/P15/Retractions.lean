import P15.Products

namespace P15
open Tm
variable {Γ : Cx} {A B C X : Ty}

theorem Op.wk (f : Op A B) (x : Tm Γ A) :
    (f.act x).wk (B := X) = f.act x.wk := by
  rw [← shift_eq, f.natural, shift_eq]

def Op.pre (u : Op A B) (C : Ty) : Op (.arr B C) (.arr A C) where
  act := fun f => lam (app f.wk (u.act (var .vz)))
  natural := by
    intro Γ Δ x σ
    simp only [sub, wk_sub, u.natural, Sub.up]

theorem Op.pre_apply (u : Op A B) (f : Tm Γ (.arr B C)) (x : Tm Γ A) :
    BetaEta (app ((u.pre C).act f) x) (app f (u.act x)) := by
  have p := Conv.appβ (e := true) (app f.wk (u.act (var .vz))) x
  simp only [fill, sub, wk_cons, sub_ids, u.natural, Sub.cons] at p
  exact p

def Retraction.domain (r : Retraction A B) (C : Ty) :
    Retraction (.arr A C) (.arr B C) where
  enc := r.dec.pre C
  dec := r.enc.pre C
  retract := by
    intro Γ f
    refine Conv.trans (lamCongr ?_) (Conv.arrη rfl f).symm
    change BetaEta (app ((r.dec.pre C).act f).wk (r.enc.act (var .vz))) _
    rw [Op.wk]
    exact (r.dec.pre_apply _ _).trans
      ((theory true).applyBoth (.refl f.wk) (r.retract (var .vz)))

def fromZero (C : Ty) : Retraction (.arr .zero C) .one where
  enc := ⟨fun _ => star, by intros; rfl⟩
  dec := ⟨fun _ => lam (abort (var .vz)), by intros; rfl⟩
  retract := by
    intro Γ f
    exact (lamCongr (Conv.zeroη rfl (var .vz) _ _)).trans (Conv.arrη rfl f).symm

def fromOne (C : Ty) : Retraction (.arr .one C) C where
  enc := ⟨fun f => app f star, by intros; rfl⟩
  dec := ⟨fun t => lam t.wk, by intros; simp only [sub, wk_sub]⟩
  retract := by
    intro Γ f
    have p := (theory true).applyBoth (Conv.refl (f.wk (B := .one)))
      (Conv.oneη rfl (var .vz)).symm
    exact (lamCongr p).trans (Conv.arrη rfl f).symm

def inLeft (A B : Ty) : Op A (.sum A B) := ⟨left, by intros; rfl⟩
def inRight (A B : Ty) : Op B (.sum A B) := ⟨right, by intros; rfl⟩

def branches (A B C : Ty) : Op (.arr (.sum A B) C) (.prod (.arr A C) (.arr B C)) where
  act := fun f => pair (((inLeft A B).pre C).act f) (((inRight A B).pre C).act f)
  natural := by intros; simp only [sub, Op.natural]

def byTag (A B C : Ty) : Op (.prod (.arr A C) (.arr B C)) (.arr (.sum A B) C) where
  act := fun p => lam (split (var .vz) (app (fst p).wk.wk (var .vz))
    (app (snd p).wk.wk (var .vz)))
  natural := by intros; simp only [sub, Sub.up, wk_sub]

theorem twicePre {f : Tm Γ (.arr B C)} {g : Tm Γ (.arr A C)} (u : Op A B)
    (h : BetaEta g ((u.pre C).act f)) :
    BetaEta (app (g.wk (B := X)).wk (var (.vz (A := A))))
      (app f.wk.wk (u.act (var .vz))) := by
  have p := (theory true).applyBoth ((h.wk (B := X)).wk (B := A)) (.refl (var .vz))
  rw [Op.wk, Op.wk] at p
  exact p.trans (u.pre_apply _ _)

def fromSum (A B C : Ty) :
    Retraction (.arr (.sum A B) C) (.prod (.arr A C) (.arr B C)) where
  enc := branches A B C
  dec := byTag A B C
  retract := by
    intro Γ f
    let u : Tm (.sum A B :: Γ) (.sum A B) := var .vz
    have expand := sum_expand (app f.wk.wk (var .vz)) u
    simp only [fill, via, sub, wk_cons, sub_ids, shift_eq, Sub.cons] at expand
    let p := ((inLeft A B).pre C).act f
    let q := ((inRight A B).pre C).act f
    have l := twicePre (X := .sum A B) (f := f) (inLeft A B) (.fstβ p q)
    have r := twicePre (X := .sum A B) (f := f) (inRight A B) (.sndβ p q)
    exact (lamCongr ((splitCongr (s := u) l r).trans expand.symm)).trans (Conv.arrη rfl f).symm

def curryOp (A B C : Ty) : Op (.arr (.prod A B) C) (.arr A (.arr B C)) where
  act := fun f => lam (lam (app f.wk.wk (pair (var (.vs .vz)) (var .vz))))
  natural := by intros; simp only [sub, Sub.up, wk_sub]; rfl

def uncurryOp (A B C : Ty) : Op (.arr A (.arr B C)) (.arr (.prod A B) C) where
  act := fun f => lam (app (app f.wk (fst (var .vz))) (snd (var .vz)))
  natural := by intros; simp only [sub, Sub.up, wk_sub]

theorem curry_apply (f : Tm Γ (.arr (.prod A B) C)) (x : Tm Γ A) (y : Tm Γ B) :
    BetaEta (app (app ((curryOp A B C).act f) x) y) (app f (pair x y)) := by
  have p := Conv.appβ (e := true)
    (lam (A := B) (app f.wk.wk (pair (var (.vs .vz)) (var .vz)))) x
  simp only [fill, sub, wk_sub, wk_cons, sub_ids, Sub.up, Sub.cons] at p
  have q := Conv.appβ (e := true) (app f.wk (pair x.wk (var .vz))) y
  simp only [fill, sub, wk_cons, sub_ids, Sub.cons] at q
  exact ((theory true).applyBoth p (.refl y)).trans q

def fromProd (A B C : Ty) :
    Retraction (.arr (.prod A B) C) (.arr A (.arr B C)) where
  enc := curryOp A B C
  dec := uncurryOp A B C
  retract := by
    intro Γ f
    let p : Tm (.prod A B :: Γ) (.prod A B) := var .vz
    have h := curry_apply f.wk (fst p) (snd p)
    rw [← Op.wk] at h
    have k := (theory true).applyBoth (.refl f.wk) (Conv.prodη rfl p).symm
    exact (lamCongr (h.trans k)).trans (Conv.arrη rfl f).symm

/-- An inductive certificate of being built from 0, 1, +, × and retracts. -/
inductive Small : Ty → Prop where
  | zero : Small .zero
  | one : Small .one
  | sum : Small U → Small W → Small (.sum U W)
  | prod : Small U → Small W → Small (.prod U W)
  | retract : Retraction U W → Small W → Small U

theorem Small.dense (h : Small A) : Dense A := by
  induction h with
  | zero => exact denseZero
  | one => exact denseOne
  | sum _ _ a b => exact a.sum b
  | prod _ _ a b => exact a.prod b
  | retract r _ b => exact b.ofRetraction r

theorem Small.arr (a : Small A) (b : Small B) : Small (.arr A B) := by
  induction a generalizing B with
  | zero => exact .retract (fromZero _) .one
  | one => exact .retract (fromOne _) b
  | sum _ _ i j => exact .retract (fromSum _ _ _) (.prod (i b) (j b))
  | prod _ _ i j => exact .retract (fromProd _ _ _) (i (j b))
  | retract r _ i => exact .retract (r.domain _) (i b)

theorem ground_small (a : A.ground) : Small A := by
  induction A with
  | atom => exact False.elim a
  | zero => exact .zero
  | one => exact .one
  | sum _ _ i j => exact .sum (i a.1) (j a.2)
  | prod _ _ i j => exact .prod (i a.1) (j a.2)
  | arr _ _ i j => exact .arr (i a.1) (j a.2)

end P15
