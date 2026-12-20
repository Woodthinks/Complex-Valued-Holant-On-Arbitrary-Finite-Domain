import Holant.ChannelFlagWalkSeed
import Holant.ClassicalRouteCut

/-! Transport of the local row, its positions and their bond decision
through the equality of the physical and numerical source vertices. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change
open scoped Classical

theorem transport_row_value {V : Type} {A B : V → Type} {v w : V}
    (f : ∀ u,A u → B u) (h : v = w) (a : A w) :
    f v (h.symm ▸ a) = (h.symm ▸ f w a : B v) := by
  subst w
  rfl

theorem transport_position_value {V B : Type} {A : V → Type} {v w : V}
    (f : ∀ u,A u → B) (h : v = w) (a : A w) : f v (h.symm ▸ a) = f w a := by
  subst w
  rfl

theorem transport_position_ne {V : Type} {A : V → Type} {v w : V}
    (h : v = w) {i j : A w} (ne : i ≠ j) : (h.symm ▸ i : A v) ≠ (h.symm ▸ j : A v) := by
  subst w
  exact ne

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (f : ∀ u,Change.Config (Local I (fun _ => D) u) → ℂ)

omit [DecidableEq D] in
theorem transport_row_bond {v w : V} (h : v = w) (a : W.LabelsAt w)
    (i j : W.Positions w) {c m : ℂ}
    (R : Change.Ready (c • W.ketAt f w a))
    (R' : Change.Ready (m • W.ketAt f v (h.symm ▸ a))) :
    R'.Bond (h.symm ▸ i) (h.symm ▸ j) ↔ R.Bond i j := by
  subst w
  exact R'.scale_bond R

end Holant.Pauli.Sites.Selection
