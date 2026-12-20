import Holant.MachineRegisteredRegularScaled
import Holant.MachineScanPlace
import Holant.ClassicalUniformCenterProductIdentity

/-! The uniform center and prefix fusion use only inverses of positive
slot dimensions.  Their nonzero Gram eigenvalues survive whenever the
characteristic exceeds those dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Scalar
open Descent Channel.Filtration.ReplayOp

variable {K : Type} [Field K] (v : Place K) {p n : ℕ} [CharP K p]

theorem nat_good_of_lt (positive : 0 < n) (small : n < p) : Good v (n : ℂ) := by
  have nonzero : (n : K) ≠ 0 := by
    intro zero
    exact small.not_ge (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p n).mp zero))
  exact (Scalar.nat v n).good nonzero

theorem inv_nat_pow_good_of_lt (positive : 0 < n) (small : n < p) (m : ℕ) :
    Good v ((n : ℂ)⁻¹ ^ m) := by
  have nonzero : (n : K) ≠ 0 := by
    intro zero
    exact small.not_ge (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p n).mp zero))
  have scalar := ((Scalar.nat v n).inv nonzero).pow m
  exact scalar.good (pow_ne_zero m (inv_ne_zero nonzero))

end Holant.Oracle.Chart.Transfer.Scalar

namespace Holant.Pauli.History
open Matrix Channel Channel.Filtration Channel.Filtration.ReplayOp
  Channel.Filtration.Spectra Oracle.Chart.Transfer Descent
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  (v : Place K) {p n : ℕ} [CharP K p]

theorem productRange_fuse_regular (A B P : Op (X × X))
    (positive : P.PosSemidef) (idempotent : P * P = P)
    (hn : 0 < n) (small : n < p)
    (fused : Link.fuse (A ⊗ₖ B) = (n : ℂ)⁻¹ • P) :
    Replay.regular (Good v)
      (Link.fuse (A ⊗ₖ B) * (Link.fuse (A ⊗ₖ B))ᴴ) := by
  have gram : Link.fuse (A ⊗ₖ B) * (Link.fuse (A ⊗ₖ B))ᴴ =
      ((n : ℂ)⁻¹ ^ 2) • P := by
    rw [fused,Matrix.conjTranspose_smul,positive.isHermitian.eq,Matrix.smul_mul,
      Matrix.mul_smul,idempotent,smul_smul]
    simp [pow_two]
  rw [gram]
  refine regular_scaled_idempotent P ((n : ℂ)⁻¹ ^ 2) idempotent (Good := Good v) ?_
  intro _
  exact Scalar.inv_nat_pow_good_of_lt v hn small 2

theorem productRange_plain_regular (A B P : Op (X × X))
    (positive : P.PosSemidef) (idempotent : P * P = P)
    (fused : Link.fuse (A ⊗ₖ B) = P) :
    Replay.regular (Good v)
      (Link.fuse (A ⊗ₖ B) * (Link.fuse (A ⊗ₖ B))ᴴ) := by
  have gram : Link.fuse (A ⊗ₖ B) * (Link.fuse (A ⊗ₖ B))ᴴ = P := by
    rw [fused,positive.isHermitian.eq,idempotent]
  rw [gram,← one_smul ℂ P]
  refine regular_scaled_idempotent P 1 idempotent (Good := Good v) ?_
  intro _
  simpa using (Scalar.nat v 1).good (by simp)

end Holant.Pauli.History

namespace Holant.Pauli.UniformCenter
open Matrix Channel Channel.Filtration Channel.Filtration.ReplayOp
  Channel.Filtration.Spectra Oracle.Chart.Transfer Descent
open scoped Classical MatrixOrder ComplexOrder

variable {X G K : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] [Field K] (v : Place K) (T : Projective X G)

theorem pauli_rangeGram : rangeGram (pauliSpan T) = pauliSpan T := by
  rw [rangeGram,pauliSpan_rearrange_fixed T,(pauliSpan_positive T).isHermitian.eq,
    pauliSpan_idempotent T]

theorem pauli_rangeSupport : rangeSupport (pauliSpan T) = pauliSpan T := by
  have support : SupportOf (rangeGram (pauliSpan T)) (pauliSpan T) := by
    rw [pauli_rangeGram T]
    exact ⟨(pauliSpan_positive T).isHermitian.eq,pauliSpan_idempotent T,fun _ zero => zero⟩
  exact (support.eq_powerAt (rangeGram_positive _)).symm

theorem pauli_centerGram : centerGram (pauliSpan T) = pauliSpan T := by
  rw [centerGram,pauli_rangeSupport T,(pauliSpan_positive T).isHermitian.eq,
    pauliSpan_idempotent T,pauliSpan_idempotent T]

theorem pauli_range_regular : Replay.regular (Good v) (rangeGram (pauliSpan T)) := by
  rw [pauli_rangeGram T,← one_smul ℂ (pauliSpan T)]
  refine regular_scaled_idempotent (pauliSpan T) 1 (pauliSpan_idempotent T) (Good := Good v) ?_
  intro _
  simpa using (Scalar.nat v 1).good (by simp)

theorem pauli_center_regular : Replay.regular (Good v) (centerGram (pauliSpan T)) := by
  rw [pauli_centerGram T,← one_smul ℂ (pauliSpan T)]
  refine regular_scaled_idempotent (pauliSpan T) 1 (pauliSpan_idempotent T) (Good := Good v) ?_
  intro _
  simpa using (Scalar.nat v 1).good (by simp)

end Holant.Pauli.UniformCenter
