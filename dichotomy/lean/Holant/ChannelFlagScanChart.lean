import Holant.ChannelFlagScanGate
import Holant.ClassicalGrid

/-!
# The coordinate matrix of a replayed slot exchange
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Controlled.Axes Link
open scoped Classical Kronecker

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]
    (e : Word X ↪ D) (i : I) {G : View K D}

open Holant.Pauli Holant.Cook.Directed
variable [∀ i, Nonempty (X i)]

omit [∀ i, Fintype (X i)] in
theorem axis_in_chart (T : Op ℂ (X i)) :
    axis i T = (T ⊗ₖ (1 : Op ℂ (Slot.rest X i))).submatrix
      (Slot.separate X i) (Slot.separate X i) := by
  ext x y
  change axis i T x y = T (x i) (y i) *
    (1 : Op ℂ (Slot.rest X i)) ((Change.Bundle.view X {i}ᶜ).read x)
      ((Change.Bundle.view X {i}ᶜ).read y)
  rw [Matrix.one_apply]
  have hs := (Change.Bundle.view X {i}ᶜ).eq x y
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [axis_at i _ x y h,ite_eq_left (hs.mpr fun j hj => h j (by simpa using hj)),mul_one]
  rw [axis_away i _ x y h,ite_eq_right (fun g => h (fun j hj => hs.mp g j (by simpa using hj))),mul_zero]

omit [Fintype D] [DecidableEq D] in
theorem action_in_chart (V : Matrix D (Word X) ℂ) (T : Op ℂ (X i)) :
    Slot.action (Slot.chart V i) T = Channel.expand V (axis i T) := by
  let q := Slot.separate X i
  have h : V = (Slot.chart V i).submatrix id q := by
    ext a b
    simp [q,Slot.chart]
  rw [axis_in_chart]
  conv_rhs => rw [h,Channel.expand,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  rfl

omit [Fintype D] [∀ i, Nonempty (X i)] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem inc_adjoint : (inc ℂ e)ᴴ = (inc ℂ e)ᵀ := by
  ext x y
  simp [inc]

omit [Fintype D] in
theorem coordinate_exchange : Slot.exchange (inc ℂ e) {i} = gate e i ℂ := by
  rw [Slot.exchange_chart,Slot.opposite,gate]
  simp only [action_in_chart,Channel.expand,inc_adjoint,extend]


end ReplayOp
end Holant.Channel.Filtration