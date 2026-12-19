import Holant.ChannelRankStratum

/-! A spectral gap on the joint bundle of the first two ports suffices to
prove the projection criterion for a supported channel. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix Filter Topology Gauge
open scoped MatrixOrder ComplexOrder

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Fintype K] {V : K → Matrix X Y ℂ}

private theorem trace_lower {T : Four X} (h : unitalTensor T) : 1 ≤ trace (right (splitJoint T)) := by
  have ht := (sub_nonneg.mpr (unital_left_gap h)).posSemidef.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')] at ht
  rw [right_trace, ← left_trace]
  exact sub_nonneg.mp ht

/-- An eventual common positive spectral gap along the realigned powers
prevents their joint rank from dropping at the fixed-space projection. -/
theorem projection_of_power_gap (h : Supported V) {d : ℂ} (hd : 0 < d)
    (hg : ∀ᶠ n : ℕ in atTop,
      let R := right (splitJoint (bend (linear V ^ n)))
      d • R ≤ R * R) : IsProjection V := by
  let R := fun n : ℕ => right (splitJoint (bend (linear V ^ n)))
  have hp (n : ℕ) : (R n).PosSemidef := right_pos (splitJoint_positive _)
  have ht : Tendsto R atTop (𝓝 (right (splitJoint (bend (expectation h))))) :=
    ((continuous_right.comp continuous_splitJoint).tendsto _).comp (power_bend_tendsto h)
  have hr : ∀ᶠ n in atTop, (R n).rank = (right (splitJoint (bend (expectation h)))).rank := by
    apply rank_persistence ht hp hd
    filter_upwards [hg] with n hn
    intro U p he i hi
    change d • R n ≤ R n * R n at hn
    have hx := sand_mono U.val hn
    rw [sand_scale, sand_mul, he, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul,
      ← sub_nonneg, Matrix.diagonal_sub, Matrix.nonneg_iff_posSemidef,
      Matrix.posSemidef_diagonal_iff] at hx
    have hpos : (sand U.val (R n)).PosSemidef := (hp n).mul_mul_conjTranspose_same U.val
    rw [he] at hpos
    have hp0 := Matrix.posSemidef_diagonal_iff.mp hpos i
    have hpi : 0 < p i := lt_of_le_of_ne hp0 hi.symm
    apply (le_of_mul_le_mul_right (sub_nonneg.mp (hx i)) hpi).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (trace_lower (power_bend_unital h n)) hp0
  obtain ⟨n,hn,hne⟩ := ((eventually_gt_atTop (0 : ℕ)).and hr).exists
  apply (projection_iff_diagramMatrix_rank h n hn).mpr
  simpa only [R,splitJoint_rank] using hne

end Holant.Channel
