import Holant.ClassicalFlowPeer
import Holant.ChannelFlagSurveySpots

/-! The two incidence views of a wire identify the underlying coordinates
and conjugate the chosen frames. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Profile
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}


variable {t : N.Sources} {X : N.Profile t.val} {Y : N.Profile (N.σ t.val)}

theorem flip_both (e : Y = X.reverse (t := t)) (a : X.Point) :
    HEq a.1 (flip t e a).1 ∧ HEq a.2 (flip t e a).2 := by
  subst Y
  exact ⟨HEq.rfl,HEq.rfl⟩

theorem flip_columns (e : Y = X.reverse (t := t)) (a : X.Point)
    (F : X.Frames) (G : Y.Frames)
    (h : HEq G (fun (j : X.J) (i : X.L.I) => FiniteForm.opposite (F j i))) :
    let b := flip t e a
    let M := wire t e a
    (∀ i : X.Fiber a,∀ j : Y.Fiber b,HEq i j → ∀ x,
      (M * (G b.1 b.2).valᴴ) x j = (F a.1 a.2).val i x) ∧
    ∀ i : Y.Fiber b,∀ j : X.Fiber a,HEq i j → ∀ x,
      (Mᵀ * (F a.1 a.2).valᴴ) x j = (G b.1 b.2).val i x := by
  subst Y
  rw [eq_of_heq h]
  let U := F a.1 a.2
  constructor
  · intro i j he x
    have he' : i = j := eq_of_heq he
    subst j
    change ((1 : Op (X.Fiber a)) * (FiniteForm.opposite U).valᴴ) x i = U.val i x
    rw [Matrix.one_mul,Matrix.conjTranspose_apply]
    exact star_star _
  intro i j he x
  have he' : i = j := eq_of_heq he
  subst j
  change ((1 : Op (X.Fiber a))ᵀ * U.valᴴ) x i = (FiniteForm.opposite U).val i x
  rw [Matrix.transpose_one,Matrix.one_mul]
  rfl

end Holant.Pauli.Sites.Profile

namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical ComplexOrder
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

open Channel.Filtration.Physical (Input)
variable {f : Input ℂ D I} {x y z : W.Point} {n : ℕ}
  {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}


theorem Wire.coordinates (w : W.Wire x y M) :
    HEq x.2.1 y.2.1 ∧ HEq x.2.2 y.2.2 := by
  cases w with
  | forward t a => exact Profile.flip_both (W.dual t) a
  | backward t a =>
    have h := Profile.flip_both (W.dual t) a
    exact ⟨h.1.symm,h.2.symm⟩

theorem Wire.ends (w : W.Wire x y M) (h : Aligned N.sides pin) :
    pin y.1 = ((pin x.1).1,!(pin x.1).2) := by
  cases w with
  | forward t a => exact h t
  | backward t a =>
    have ht : pin (N.σ t.val) = ((pin t.val).1,!(pin t.val).2) := h t
    change pin t.val = ((pin (N.σ t.val)).1,!(pin (N.σ t.val)).2)
    rw [ht,Bool.not_not]

theorem Wire.columns (w : W.Wire x y M) (h : W.Opposite F)
    (i : SpaceAt x) (j : SpaceAt y) (he : HEq i j) (l : SpaceAt x) :
    (M * (chosen F y).valᴴ) l j = (chosen F x).val i l := by
  cases w with
  | forward t a =>
    exact (Profile.flip_columns (W.dual t) a _ _ (h t)).1 i j he l
  | backward t a =>
    exact (Profile.flip_columns (W.dual t) a _ _ (h t)).2 i j he l

end Holant.Pauli.Sites.Selection
