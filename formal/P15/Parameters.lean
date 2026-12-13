import P15.Bicartesian

/-! Products with parameters preserve the initial object and binary
    coproducts. These consequences of exponentials justify elimination
    and uniqueness in arbitrary contexts. -/
namespace P15.BCCC
variable (C : BCCC) {W X Y Z A B D : C.Obj}

theorem seq_pair (h : C.Hom W X) (f : C.Hom X A) (g : C.Hom X B) :
    C.seq h (C.pair f g) = C.pair (C.seq h f) (C.seq h g) := by
  have e := C.pair_eta (C.seq h (C.pair f g))
  rw [C.assoc,C.assoc,C.pair_fst,C.pair_snd] at e
  exact e.symm

theorem pair_id : C.pair C.fst C.snd = (C.id : C.Hom (C.prod X Y) _) := by
  have e := C.pair_eta (C.id (X := C.prod X Y))
  rw [C.id_seq,C.id_seq] at e
  exact e

def lift (h : C.Hom W X) (A : C.Obj) : C.Hom (C.prod W A) (C.prod X A) :=
  C.pair (C.seq C.fst h) C.snd

theorem pair_lift (h : C.Hom W X) (f : C.Hom X Y) (g : C.Hom W A) :
    C.seq (C.pair h g) (C.lift f A) = C.pair (C.seq h f) g := by
  rw [lift,C.seq_pair,← C.assoc,C.pair_fst,C.pair_snd]

def applyTo (f : C.Hom X (C.arr A B)) (a : C.Hom X A) : C.Hom X B :=
  C.seq (C.pair f a) C.ev

theorem seq_apply (h : C.Hom W X) (f : C.Hom X (C.arr A B)) (a : C.Hom X A) :
    C.seq h (C.applyTo f a) = C.applyTo (C.seq h f) (C.seq h a) := by
  rw [applyTo,← C.assoc,C.seq_pair,applyTo]

theorem beta (h : C.Hom W X) (f : C.Hom (C.prod X A) B) (a : C.Hom W A) :
    C.applyTo (C.seq h (C.curry f)) a = C.seq (C.pair h a) f := by
  have e := congrArg (C.seq (C.pair h a)) (C.curry_beta f)
  rw [← C.assoc,C.seq_pair,← C.assoc,C.pair_fst,C.pair_snd] at e
  exact e

theorem seq_curry (h : C.Hom W X) (f : C.Hom (C.prod X A) B) :
    C.seq h (C.curry f) = C.curry (C.seq (C.lift h A) f) := by
  have e := C.curry_eta (C.seq h (C.curry f))
  rw [← C.assoc] at e
  exact e.symm.trans (congrArg C.curry (C.beta (C.seq C.fst h) f C.snd))

def swap : C.Hom (C.prod X Y) (C.prod Y X) := C.pair C.snd C.fst

theorem pair_swap (h : C.Hom W X) (a : C.Hom W A) :
    C.seq (C.pair h a) C.swap = C.pair a h := by
  rw [swap,C.seq_pair,C.pair_snd,C.pair_fst]

def transpose (f : C.Hom (C.prod X A) B) : C.Hom A (C.arr X B) :=
  C.curry (C.seq C.swap f)

theorem transpose_beta (h : C.Hom W X) (a : C.Hom W A) (f : C.Hom (C.prod X A) B) :
    C.applyTo (C.seq a (C.transpose f)) h = C.seq (C.pair h a) f := by
  rw [transpose,C.beta,← C.assoc,C.pair_swap]

theorem transpose_inj {f g : C.Hom (C.prod X A) B} (e : C.transpose f = C.transpose g) :
    f = g := by
  have t (k : C.Hom (C.prod X A) B) :
      C.applyTo (C.seq C.snd (C.transpose k)) C.fst = k := by
    rw [C.transpose_beta,C.pair_id,C.id_seq]
  exact (t f).symm.trans (by rw [e,t])

theorem strict (z : C.Hom X C.zero) (f g : C.Hom X Y) : f = g := by
  have eq : C.seq (C.fst (B := C.zero)) f = C.seq C.fst g :=
    C.transpose_inj (C.initial_ext _ _)
  have h := congrArg (C.seq (C.pair C.id z)) eq
  rw [← C.assoc,C.pair_fst,C.id_seq,← C.assoc,C.pair_fst,C.id_seq] at h
  exact h

def branch (l : C.Hom (C.prod X A) D) (r : C.Hom (C.prod X B) D) :
    C.Hom (C.prod X (C.sum A B)) D :=
  C.applyTo (C.seq C.snd (C.copair (C.transpose l) (C.transpose r))) C.fst

theorem branch_left (h : C.Hom W X) (a : C.Hom W A)
    (l : C.Hom (C.prod X A) D) (r : C.Hom (C.prod X B) D) :
    C.seq (C.pair h (C.seq a C.inl)) (C.branch l r) = C.seq (C.pair h a) l := by
  rw [branch,C.seq_apply,← C.assoc,C.pair_snd,C.assoc,C.inl_copair,C.pair_fst,C.transpose_beta]

theorem branch_right (h : C.Hom W X) (b : C.Hom W B)
    (l : C.Hom (C.prod X A) D) (r : C.Hom (C.prod X B) D) :
    C.seq (C.pair h (C.seq b C.inr)) (C.branch l r) = C.seq (C.pair h b) r := by
  rw [branch,C.seq_apply,← C.assoc,C.pair_snd,C.assoc,C.inr_copair,C.pair_fst,C.transpose_beta]

def rightMap (X : C.Obj) (k : C.Hom A B) : C.Hom (C.prod X A) (C.prod X B) :=
  C.pair C.fst (C.seq C.snd k)

theorem transpose_pre (k : C.Hom A B) (f : C.Hom (C.prod X B) D) :
    C.seq k (C.transpose f) = C.transpose (C.seq (C.rightMap X k) f) := by
  rw [transpose,C.seq_curry,transpose,← C.assoc,← C.assoc]
  have e : C.seq (C.lift k X) C.swap = C.seq C.swap (C.rightMap X k) := by
    rw [lift,C.pair_swap,rightMap,C.seq_pair,← C.assoc,swap,C.pair_fst,C.pair_snd]
  rw [e]

theorem branch_eta (f : C.Hom (C.prod X (C.sum A B)) D) :
    C.branch (C.seq (C.rightMap X C.inl) f) (C.seq (C.rightMap X C.inr) f) = f := by
  rw [branch,← C.transpose_pre,← C.transpose_pre,C.copair_eta,C.transpose_beta,
    C.pair_id,C.id_seq]

theorem branch_ext {f g : C.Hom (C.prod X (C.sum A B)) D}
    (l : C.seq (C.rightMap X C.inl) f = C.seq (C.rightMap X C.inl) g)
    (r : C.seq (C.rightMap X C.inr) f = C.seq (C.rightMap X C.inr) g) : f = g := by
  exact (C.branch_eta f).symm.trans (by rw [l,r,C.branch_eta])

theorem lift_branch (h : C.Hom W X) (l : C.Hom (C.prod X A) D) (r : C.Hom (C.prod X B) D) :
    C.seq (C.lift h (C.sum A B)) (C.branch l r) =
      C.branch (C.seq (C.lift h A) l) (C.seq (C.lift h B) r) := by
  apply C.branch_ext
  · rw [rightMap,← C.assoc,C.pair_lift,C.branch_left,C.branch_left,C.pair_id,C.id_seq]
    rfl
  · rw [rightMap,← C.assoc,C.pair_lift,C.branch_right,C.branch_right,C.pair_id,C.id_seq]
    rfl

def splitAt (t : C.Hom X (C.sum A B))
    (l : C.Hom (C.prod X A) D) (r : C.Hom (C.prod X B) D) : C.Hom X D :=
  C.seq (C.pair C.id t) (C.branch l r)

theorem seq_split (h : C.Hom W X) (t : C.Hom X (C.sum A B))
    (l : C.Hom (C.prod X A) D) (r : C.Hom (C.prod X B) D) :
    C.seq h (C.splitAt t l r) =
      C.splitAt (C.seq h t) (C.seq (C.lift h A) l) (C.seq (C.lift h B) r) := by
  rw [splitAt,splitAt,← C.assoc,C.seq_pair,C.seq_id,← C.lift_branch,
    ← C.assoc (C.pair C.id _),C.pair_lift,C.id_seq]

end P15.BCCC
