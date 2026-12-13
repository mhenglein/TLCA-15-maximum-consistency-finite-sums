/-!
Finite sets with an explicit list and decidable equality. Repetitions are
harmless. The partial table representation works even if the codomain is
empty. It never requires a default element.
-/
namespace P15
variable {α β : Type}

structure Listing (α : Type) where
  elems : List α
  covers : ∀ x, x ∈ elems
  eq : DecidableEq α

namespace Listing

def empty : Listing Empty := ⟨[], (fun x => nomatch x), inferInstance⟩
def unit : Listing Unit := ⟨[()], by intro x; cases x; simp, inferInstance⟩

def sum (a : Listing α) (b : Listing β) : Listing (Sum α β) := by
  letI := a.eq
  letI := b.eq
  refine ⟨a.elems.map .inl ++ b.elems.map .inr, ?_, inferInstance⟩
  intro x
  cases x with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i, a.covers i, rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, b.covers j, rfl⟩)

def prod (a : Listing α) (b : Listing β) : Listing (α × β) := by
  letI := a.eq
  letI := b.eq
  refine ⟨a.elems.flatMap (fun x => b.elems.map (fun y => (x,y))), ?_, inferInstance⟩
  intro p
  exact List.mem_flatMap.mpr ⟨p.1, a.covers _, List.mem_map.mpr ⟨p.2, b.covers _, rfl⟩⟩

def allDec (a : Listing α) (p : α → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  if h : ∀ x ∈ a.elems, p x then isTrue (fun x => h x (a.covers x))
  else isFalse (fun f => h (fun x _ => f x))

def funEq (a : Listing α) (b : Listing β) : DecidableEq (α → β) := fun f g =>
  letI := b.eq
  match a.allDec (fun x => f x = g x) with
  | isTrue h => isTrue (funext h)
  | isFalse h => isFalse (fun e => h (congrFun e))

abbrev Table (xs : List α) (β : Type) := (x : α) → x ∈ xs → β

def blank : Table ([] : List α) β := fun _ h => False.elim (List.not_mem_nil h)

def put [DecidableEq α] (a : α) {xs : List α} (v : β) (f : Table xs β) :
    Table (a :: xs) β := fun x h =>
  if e : x = a then v else f x ((List.mem_cons.mp h).resolve_left e)

theorem put_restrict [DecidableEq α] (a : α) (xs : List α) (f : α → β) :
    put a (f a) (fun x (_ : x ∈ xs) => f x) = fun x _ => f x := by
  funext x h
  unfold put
  split
  · subst x; rfl
  · rfl

def tables [DecidableEq α] (b : Listing β) : (xs : List α) → List (Table xs β)
  | [] => [blank]
  | a :: xs => b.elems.flatMap (fun v => (tables b xs).map (put a v))

theorem tables_cover [DecidableEq α] (b : Listing β) (f : α → β) (xs : List α) :
    (fun x (_ : x ∈ xs) => f x) ∈ tables b xs := by
  induction xs with
  | nil =>
    have e : (fun x (_ : x ∈ ([] : List α)) => f x) = blank := by
      funext x hx
      cases hx
    exact List.mem_singleton.mpr e
  | cons a xs ih =>
    exact List.mem_flatMap.mpr ⟨f a, b.covers _, List.mem_map.mpr ⟨_, ih, put_restrict a xs f⟩⟩

def total (a : Listing α) (f : Table a.elems β) : α → β :=
  fun x => f x (a.covers x)

def arr (a : Listing α) (b : Listing β) : Listing (α → β) := by
  letI := a.eq
  refine ⟨(tables b a.elems).map a.total, ?_, a.funEq b⟩
  intro f
  exact List.mem_map.mpr ⟨_, tables_cover b f a.elems, rfl⟩

end Listing
end P15
