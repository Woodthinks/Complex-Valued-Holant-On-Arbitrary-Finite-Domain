import Holant.MachineFuseLift

/-! The squared spectator normalization is the reciprocal of the
spectator dimension. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open scoped Classical

variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] in
theorem factor_square_eq_inv_card : factor B * factor B = (Fintype.card B : ℂ)⁻¹ := by
  have live : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_right_cancel₀ live
  exact (unit (B := B)).trans (inv_mul_cancel₀ live).symm

omit [DecidableEq A] [Nonempty A] [DecidableEq B] in
theorem packet_normalizer_eq :
    History.normalizer A B = (Fintype.card A : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹ := by
  rw [History.normalizer,factor_square_eq_inv_card]

end Holant.Pauli.Slot.Hilbert
