import Holant.MachineCutSelect
import Holant.MachineExchangeGround

/-!
# Sector projectors from a ket

The matrix-unit subalgebra is allowed to live on a proper support.
The exchange-square algorithm recovers its copy tensor even when
the individual summands require an extension field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Pieces

open Matrix Finset
variable {H I k : Type} [Fintype H] [Field k]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {D : ∀ i, A i → A i → Matrix H H k} {m : I → ℕ}
  (h : Pieces D m)
include h

theorem action (i : I) (a b : A i) : block D i * D i a b = D i a b := by
  rw [block,Matrix.sum_mul,sum_eq_single_of_mem a (mem_univ a),h.unit,ite_eq_left rfl]
  exact fun c _ hc => by rw [h.unit,ite_eq_right hc]

theorem resolved [∀ i, Nonempty (A i)] : Cut (block D) := by
  constructor
  · intro i
    conv_lhs => rhs; rw [block]
    simp only [Matrix.mul_sum,h.action]
    rfl
  · intro i j ne
    simp only [block,Matrix.mul_sum,Matrix.sum_mul,h.cross i j ne,sum_const_zero]
  · intro i he
    obtain ⟨a⟩ := (inferInstance : Nonempty (A i))
    have e := h.action i a a
    rw [he,Matrix.zero_mul] at e
    have t := h.trace i a a
    rw [← e,Matrix.trace_zero,ite_eq_left rfl] at t
    exact h.good i t.symm

end Holant.Oracle.Chart.Pieces
