import Holant.ClassicalGridCriterion
import Holant.ClassicalArrayTable

/-!
# Supports and scales in a physical presentation

Multiplication by the inverse of the positive left marginal recovers
the entire block projection. In particular, padding cannot introduce
a false zero at a live branch.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Presentation

open Center MatchedSpace

variable {X Y A B C : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty B]
  {U : Matrix X (A × B) ℂ} {T : Op (A × C)} {R : Op (X × Y)}
  (g : Presentation U T R)

def rescale {z : ℂ} (hz : 0 < z) : Presentation U (z • T) R where
  D := g.D
  V := g.V
  iso := g.iso
  c := g.c / z
  pos := div_pos g.pos hz
  result := by
    have he : padded B g.D (z • T) = z • padded B g.D T := by
      ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨j,k⟩⟩
      simp only [padded_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
    rw [he,expand_scalar,smul_smul,div_mul_cancel₀ _ hz.ne',← g.result]

include g

omit [Fintype X] [DecidableEq A] [Nonempty B] in
theorem zero (ht : T = 0) : R = 0 := by
  have he : padded B g.D T = 0 := by ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨j,k⟩⟩; simp [padded_apply,ht]
  rw [g.result,he,expand,Matrix.mul_zero,Matrix.zero_mul,smul_zero]

omit [Nonempty B] in
theorem supported (hu : Uᴴ * U = 1) : (U * Uᴴ) * left R = left R := by
  rw [g.marginal,Matrix.mul_smul,← action_one,action_mul hu,Matrix.one_mul]

omit [Nonempty B] in
theorem recover (hu : Uᴴ * U = 1) (ht : (left T).PosDef) (M : Op X)
    (hm : M * left R = left R) : M * (U * Uᴴ) = U * Uᴴ := by
  rw [g.marginal,Matrix.mul_smul] at hm
  have hs : 0 < g.c * Fintype.card g.D := mul_pos g.pos (Nat.cast_pos.mpr Fintype.card_pos)
  have he := (smul_right_injective _ hs.ne') hm
  obtain ⟨W,hw⟩ := ht.isUnit
  have hf := congrArg (fun A => A * action U (↑W⁻¹)) he
  rw [Matrix.mul_assoc,action_mul hu,← hw,Units.mul_inv,action_one] at hf
  exact hf

omit [Nonempty B] in
theorem nonzero (hu : Uᴴ * U = 1) (ht : (left T).PosDef) (hv : U * Uᴴ ≠ 0) : R ≠ 0 := by
  intro hz
  have he := g.recover hu ht 0 (by rw [hz,Matrix.zero_mul]; ext; simp [left])
  exact hv (by rw [← he,Matrix.zero_mul])

end Slot.Presentation

end Holant.Pauli

