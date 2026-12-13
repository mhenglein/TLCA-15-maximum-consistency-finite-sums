import P15.Readout

/-! Unrestricted cancellation and the atom case rule. -/
namespace P15.Tracking
open Tm Guarded
variable {Γ : Cx} {A : Ty} {i : Nat} {p : Tm Γ two}

theorem AgreeOn.solve {a b : Route Γ i A} {s t : Tm Γ A}
    (h : AgreeOn p a b) (u : a.Valid Robust p s) (v : b.Valid AnyArg p t)
    (e : Along p s t) : Along p (a.call s) (b.call t) := by
  induction a with
  | done => cases b; exact e
  | arg x a j =>
    cases b with
    | arg y b => exact j h.tail u.2 v.2 (e.app (u.1.atId h.input))
  | @fst X Y a j =>
    cases b with
    | fst b => exact j (fieldL Y h) u v (e.use (Tm.fst (var .vz)))
    | snd b => exact (field_diff a b (h .ids)).impossible _ _
  | @snd X Y a j =>
    cases b with
    | fst b => exact (field_diff b a (fun k => (h .ids k).symm)).impossible _ _
    | snd b => exact j (fieldR X h) u v (e.use (Tm.snd (var .vz)))
  | @inL X Y x a j =>
    cases b with
    | inL y b => exact j (fieldL Y h) u.2 v.2 (e.payloadL u.1 x y)
    | inR y b => exact (field_diff a b (h .ids)).impossible _ _
  | @inR X Y x a j =>
    cases b with
    | inL y b => exact (field_diff b a (fun k => (h .ids k).symm)).impossible _ _
    | inR y b => exact j (fieldR X h) u.2 v.2 (e.payloadR u.1 x y)

theorem compare_access : AccessComparison := by
  intro Γ p i s t l r h
  obtain ⟨A,f,a,u,rfl⟩ : ∃ (A : Ty) (f : Var Γ A) (a : Route Γ i A),
      a.Valid Robust p (var f) ∧ s = a.call (var f) := l.route .done True.intro
  obtain ⟨B,g,b,v,rfl⟩ : ∃ (B : Ty) (g : Var Γ B) (b : Route Γ i B),
      b.Valid AnyArg p (var g) ∧ t = b.call (var g) := r.route .done True.intro
  by_cases w : index f = index g
  · obtain ⟨rfl,rfl⟩ := index_inj f g w
    exact (h.equal a b f u v).solve u v (.refl _)
  · exact (h.distinct a b f g u v w).impossible _ _

theorem cancellation : Cancellation := cancel_of_access compare_access

theorem atomCase : AtomCase := cancel_atom cancellation

theorem maximum_iff_fixed : Maximum BetaEta ↔ Transfer.FixedReflection :=
  Transfer.maximum_iff_fixed.trans ⟨And.right,fun h => ⟨atomCase,h⟩⟩

theorem maximum_iff_paths_only : Maximum BetaEta ↔ PathReflection :=
  maximum_iff_fixed.trans fixed_iff_paths

end P15.Tracking
