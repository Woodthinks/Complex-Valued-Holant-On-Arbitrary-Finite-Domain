import Holant.ChannelFlagSupportMin
import Holant.ChannelLog

/-!
# Invertible paths on a common support

Replace the logarithm of a zero eigenvalue by an arbitrary finite number.
The resulting matrix path is invertible and acts by ordinary supported
powers on the minimizing operator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)

def price (r x : ℝ) := if x = 0 then r else Real.log x

def tilt (V : Rot D) (q : D → ℝ) (t : ℝ) : M D :=
  realRotate V (fun i => Real.exp (t * q i))

theorem tilt_zero (V : Rot D) (q : D → ℝ) : tilt V q 0 = 1 := by
  simpa [tilt,realRotate,Pi.one_def] using rotateDiagonal_one V

theorem tilt_cancel (V : Rot D) (q : D → ℝ) (t : ℝ) :
    tilt V q t * tilt V q (-t) = 1 := by
  unfold tilt realRotate
  rw [rotateDiagonal_mul,← rotateDiagonal_one V]
  apply congrArg (rotateDiagonal _)
  funext i
  simp only [Pi.mul_apply,Pi.one_apply,← Complex.ofReal_mul,← Real.exp_add,
    neg_mul,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]

variable {M : Gauge.M D}

theorem tilt_support (hm : M.PosSemidef) (r t : ℝ) :
    tilt hm.isHermitian.eigenvectorUnitary (price r ∘ hm.isHermitian.eigenvalues) t *
      powerAt hm 0 = powerAt hm t := by
  unfold tilt realRotate powerAt
  rw [rotateDiagonal_mul]
  apply congrArg (rotateDiagonal _)
  funext i
  by_cases he : hm.isHermitian.eigenvalues i = 0
  · simp [he]
  simp [price,he,Real.rpow_def_of_pos ((hm.eigenvalues_nonneg i).lt_of_ne (Ne.symm he)),mul_comm]

theorem tilt_support' (hm : M.PosSemidef) (r t : ℝ) :
    powerAt hm 0 *
      tilt hm.isHermitian.eigenvectorUnitary (price r ∘ hm.isHermitian.eigenvalues) t =
        powerAt hm t := by
  rw [← tilt_support hm r t]
  unfold tilt realRotate powerAt
  rw [rotateDiagonal_mul,rotateDiagonal_mul,mul_comm]

theorem Minimum.tilt_min [Nonempty D] (H : Physical S) (m : Minimum S T U) (a : C)
    (hm : M.PosSemidef) (hg : (spot D (a,false)).Allows S M) (hf : Fits U a (powerAt hm 0))
    (r t : ℝ) :
    let R := tilt hm.isHermitian.eigenvectorUnitary (price r ∘ hm.isHermitian.eigenvalues)
    normSq U ≤ normSq (slot a (R t) * U * slot a (R (-t))) := by
  apply m.norm _ (m.limit_again (subset_closure (local_group a (tilt_cancel _ _ t) U)))
  have hv := m.mem.power H a hm hg t (-t)
  rw [← tilt_support hm r t,← tilt_support' hm r (-t),slot_mul,slot_mul,
    Matrix.mul_assoc _ _ U,hf.1,← Matrix.mul_assoc,Matrix.mul_assoc _ U,hf.2] at hv
  exact hv

end Holant.Many.Restart