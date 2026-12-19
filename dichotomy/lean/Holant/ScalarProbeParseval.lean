import Holant.ScalarProbeUnits
import Holant.ClassicalLineRead

/-! Parseval for a complete Pauli line system. The normalization in the
matrix basis contributes exactly the dimension of the carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel
open scoped Classical

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] [DecidableEq G] (T : Projective X G)

theorem probe_parseval (M : Op X) :
    (∑ g, star (trace ((T.U g)ᴴ * M)) * trace ((T.U g)ᴴ * M)) =
      (Fintype.card X : ℂ) * trace (Mᴴ * M) := by
  let U := T.readerFrame.columnsMatrix
  let x := pack M
  let y := Uᴴ *ᵥ x
  let a (g : G) := trace ((T.U g)ᴴ * M)
  have hy (g : G) : y g = star (scale X) * a g := by
    have he : (Uᴴ g) = star (scale X • pack (T.U g)) := by
      funext p
      rfl
    change (Uᴴ g) ⬝ᵥ x = _
    rw [he]
    have hs : star (scale X • pack (T.U g)) = star (scale X) • star (pack (T.U g)) := by
      ext p
      simp
    rw [hs,smul_dotProduct,pack_trace,smul_eq_mul]
  have hinner : star y ⬝ᵥ y = trace (Mᴴ * M) := by
    dsimp only [y]
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
      Matrix.conjTranspose_conjTranspose,T.complete_columns,Matrix.one_mulVec,pack_trace]
  have hsum : star y ⬝ᵥ y = (Fintype.card X : ℂ)⁻¹ * (∑ g, star (a g) * a g) := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Pi.star_apply,hy,star_mul,star_star,← scale_sq]
    ring
  rw [hinner] at hsum
  change (∑ g, star (a g) * a g) = _
  rw [hsum,← mul_assoc,mul_inv_cancel₀ (Splitting.card_ne (X := X)),one_mul]

end Holant.Pauli.Projective
