import Holant.ChannelFlagPower

/-!
# Simultaneous quarter-power normalization of a pure pair

An arbitrary scalar on either marginal is allowed. The proof fixes the
same scalar on both output Grams without a choice of singular vectors.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

open Gauge Corners


theorem normalized_gram (hd : D.PosDef) :
    powerAt hd.posSemidef (-(1/2)) * D * powerAt hd.posSemidef (-(1/2)) = 1 := by
  have h (s : ℝ) : powerAt hd.posSemidef s * D = powerAt hd.posSemidef (s+1) := by
    rw [← powerAt_mul,powerAt_one]
  rw [h,powerAt_mul,show -(1/2:ℝ)+1+ -(1/2) = 0 by norm_num,powerAt_zero hd]

theorem half_left (W : Matrix X Y ℂ) (h : (W * Wᴴ).PosDef) (k : (Wᴴ * W).PosDef) :
    let V := powerAt h.posSemidef (-(1/4)) * W * powerAt k.posSemidef (-(1/4))
    V * Vᴴ = 1 ∧ Vᴴ * V = 1 := by
  have he := powerAt_intertwine h.posSemidef k.posSemidef
    (A := W) (Matrix.mul_assoc _ _ _) (-(1/4))
  have hp : -(1/4 : ℝ) + -(1/4) = -(1/2) := by norm_num
  dsimp only
  constructor
  · rw [Matrix.mul_assoc _ W _,← he,← Matrix.mul_assoc,powerAt_mul,hp,Matrix.conjTranspose_mul,
      (powerAt_pos h.posSemidef _).isHermitian.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc _ W Wᴴ,normalized_gram h]
  · rw [he,Matrix.mul_assoc,powerAt_mul,hp,Matrix.conjTranspose_mul,
      (powerAt_pos k.posSemidef _).isHermitian.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Wᴴ W,normalized_gram k]

theorem pure_pair {A : Op X} {B : Op Y} (ha : A.PosDef) (hb : B.PosDef)
    (W : Matrix X Y ℂ) {a b : ℂ} (hpa : 0 < a) (hpb : 0 < b)
    (ea : A = a • (W * Wᴴ)) (eb : B = b • (Wᴴ * W)ᵀ) :
    let V := powerAt ha.posSemidef (-(1/4)) * W * (powerAt hb.posSemidef (-(1/4)))ᵀ
    ∃ z : ℂ, 0 < z ∧ V * Vᴴ = z • (1 : Op X) ∧ Vᴴ * V = z • (1 : Op Y) := by
  have ex : (W * Wᴴ).PosDef := by
    have h := ha.smul (inv_pos.mpr hpa)
    rwa [ea,inv_smul_smul₀ hpa.ne'] at h
  have eb' : Bᵀ = b • (Wᴴ * W) := by rw [eb,Matrix.transpose_smul,Matrix.transpose_transpose]
  have ey : (Wᴴ * W).PosDef := by
    have h := hb.transpose.smul (inv_pos.mpr hpb)
    rwa [eb',inv_smul_smul₀ hpb.ne'] at h
  let c := powerSpecialization (-(1/4)) a * powerSpecialization (-(1/4)) b
  have hc : 0 < c := mul_pos (positive_specialization hpa _) (positive_specialization hpb _)
  obtain ⟨hl,hr⟩ := half_left W ex ey
  dsimp only at hl hr ⊢
  refine ⟨c * c,mul_pos hc hc,?_⟩
  rw [← power_transpose,power_scaled ha.posSemidef ex.posSemidef ea,
    power_scaled hb.posSemidef.transpose ey.posSemidef eb',
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : star c = c := (IsSelfAdjoint.of_nonneg hc.le)
  unfold c at hs ⊢
  simp only [Matrix.conjTranspose_smul,hs,Matrix.smul_mul,Matrix.mul_smul,
    hl,hr,smul_smul,and_self]

end Positive
end Holant.Channel.Filtration