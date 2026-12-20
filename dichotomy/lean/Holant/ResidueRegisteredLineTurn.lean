import Holant.ClassicalRouteTransportForm
import Holant.MachineFusePartner
import Holant.ClassicalUniformCenterComparison
import Holant.ClassicalFlat

/-! A reversed line in the input packet is the conjugate of the
opposite representative. Its phase disappears from the projector. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Slot.Toral
open scoped Classical ComplexOrder

variable {X Y I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype I] [AddCommGroup I]
    (T : Projective X I)

theorem reflected_representative (i : I) :
    ∃ c : ℂ,c * star c = 1 ∧ T.U (-i) = c • (T.U i)ᴴ := by
  obtain ⟨a,_,ha⟩ := T.closed i (-i)
  obtain ⟨b,hb⟩ := T.zero_line
  have eq : T.U (-i) = (a * b) • (T.U i)ᴴ := by
    have h := congrArg (fun A => (T.U i)ᴴ * A) ha
    rwa [← Matrix.mul_assoc,T.unit,Matrix.one_mul,add_neg_cancel,hb,smul_smul,
      Matrix.mul_smul,Matrix.mul_one] at h
  refine ⟨a*b,?_,eq⟩
  have h := T.unit (-i)
  rw [eq,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul,Matrix.mul_smul,mul_eq_one_comm.mp (T.unit i),smul_smul] at h
  rw [mul_comm]
  apply smul_left_injective ℂ (show (1 : Op X) ≠ 0 from one_ne_zero)
  simpa using h

theorem reflected_line (i : I) :
    (T.lineProjector i)ᵀ = (Fintype.card X : ℂ)⁻¹ • Channel.outer (T.U (-i))ᵀ := by
  obtain ⟨c,hc,he⟩ := T.reflected_representative i
  rw [he,Matrix.transpose_smul,UniformCenter.outer_smul,hc,one_smul,
    Projective.lineProjector,Matrix.transpose_smul]
  congr 1
  ext ⟨x,y⟩ ⟨u,v⟩
  change T.U i u v * star (T.U i x y) = star (T.U i x y) * star (star (T.U i u v))
  rw [star_star,mul_comm]

omit [Fintype Y] [Nonempty Y] [DecidableEq Y] [DecidableEq X] [Nonempty X] in
theorem outer_expansion (M : Matrix Y X ℂ) (A : Op X) :
    expand (paired M M) (outer A) = outer (M * A * Mᴴ) := by
  rw [outer,expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    paired_action,outer]

end Holant.Pauli.Projective
