import Holant.ChannelFlagEquilibrium

/-! The ordinary two-wire balance test follows from minimality along
supported powers of the two partial Gram matrices. At zero exponent
orthogonal projection fixes the operator, so the logarithm can take
any finite value on the kernel during differentiation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Channel
open scoped Kronecker MatrixOrder ComplexOrder

namespace Seal
open Restart Channel.Mixing Filter Topology

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem trace_left_lift (A : Channel.Op D) (T : Channel.Op (D × D)) :
    trace ((A ⊗ₖ (1 : Channel.Op D)) * T) = trace (A * left T) := by
  rw [← left_trace]
  congr 1
  ext i j
  simp [left,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite,ite_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem stress_left (M : Channel.Op (D × D)) (A : Channel.Op D) :
    stress M (A ⊗ₖ (1 : Channel.Op D)) =
      trace (A * (left (M * Mᴴ) - left (Mᴴ * M))) := by
  rw [stress,pair_eq,Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_sub,Matrix.trace_sub]
  congr 1
  · rw [Matrix.trace_mul_comm,Matrix.mul_assoc,trace_left_lift]
  · rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,trace_left_lift]

omit [Fintype D] in
private theorem velocity_lift {f : ℝ → Channel.Op D} {A : Channel.Op D}
    (hf : Velocity f A) :
    Velocity (fun t => f t ⊗ₖ (1 : Channel.Op D)) (A ⊗ₖ (1 : Channel.Op D)) := by
  intro x y
  exact (hf x.1 y.1).mul_const ((1 : Channel.Op D) x.2 y.2)

private theorem tilt_derivative (M : Channel.Op (D × D)) (V : Gauge.Rot D) (q : D → ℝ) :
    HasDerivAt (fun t => normSq ((tilt V q t ⊗ₖ (1 : Channel.Op D)) * M *
      (tilt V q (-t) ⊗ₖ (1 : Channel.Op D))))
      (2 * (trace (realRotate V q * (left (M * Mᴴ) - left (Mᴴ * M)))).re) 0 := by
  have hd := (((velocity_lift (tilt_velocity V q)).mul (.const M)).mul
    (velocity_lift (tilt_neg_velocity V q))).norm
  have hn (A : Channel.Op D) : (-A) ⊗ₖ (1 : Channel.Op D) = -(A ⊗ₖ (1 : Channel.Op D)) := by
    ext i j
    exact neg_mul _ _
  simpa only [neg_zero,tilt_zero,Matrix.one_kronecker_one,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_zero,add_zero,hn,Matrix.mul_neg,← sub_eq_add_neg,← stress_left,stress] using hd

variable {M : Channel.Op (D × D)} {R : Channel.Op D}

private theorem support_fixed (hr : R.PosSemidef)
    (h : normSq M ≤ normSq ((powerAt hr 0 ⊗ₖ (1 : Channel.Op D)) * M *
      (powerAt hr 0 ⊗ₖ (1 : Channel.Op D)))) :
    (powerAt hr 0 ⊗ₖ (1 : Channel.Op D)) * M * (powerAt hr 0 ⊗ₖ (1 : Channel.Op D)) = M := by
  let P := powerAt hr 0 ⊗ₖ (1 : Channel.Op D)
  have adj : Pᴴ = P := by
    unfold P
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      (powerAt_support hr).hermitian]
  have idem : P * P = P := by
    unfold P
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,powerAt_mul,zero_add]
  have eq : pair M (P * M * P) = pair (P * M) (P * M * P) := by
    rw [pair_eq,pair_eq,Matrix.conjTranspose_mul,adj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P,idem]
  exact fixed_of_norm _ _ (eq.trans (projected_right adj idem)) h

theorem stationary (hr : R.PosSemidef)
    (h : ∀ t : ℝ, normSq M ≤ normSq ((powerAt hr t ⊗ₖ (1 : Channel.Op D)) * M *
      (powerAt hr (-t) ⊗ₖ (1 : Channel.Op D)))) (r : ℝ) :
    (trace (realRotate hr.isHermitian.eigenvectorUnitary (price r ∘ hr.isHermitian.eigenvalues) *
      (left (M * Mᴴ) - left (Mᴴ * M)))).re = 0 := by
  let V := hr.isHermitian.eigenvectorUnitary
  let q := price r ∘ hr.isHermitian.eigenvalues
  let A (t : ℝ) := tilt V q t ⊗ₖ (1 : Channel.Op D)
  let P := powerAt hr 0 ⊗ₖ (1 : Channel.Op D)
  have fix : P * M * P = M := support_fixed hr (by simpa only [neg_zero] using h 0)
  have path (t : ℝ) : A t * M * A (-t) =
      (powerAt hr t ⊗ₖ (1 : Channel.Op D)) * M * (powerAt hr (-t) ⊗ₖ (1 : Channel.Op D)) := by
    calc
      _ = A t * (P * M * P) * A (-t) := by rw [fix]
      _ = (A t * P) * M * (P * A (-t)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        unfold A P V q
        rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
          tilt_support,tilt_support']
  have minimum : IsLocalMin (fun t => normSq (A t * M * A (-t))) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), normSq (A 0 * M * A (-0)) ≤ normSq (A t * M * A (-t))
    refine Eventually.of_forall fun t => ?_
    rw [path t]
    simpa only [A,neg_zero,tilt_zero,Matrix.one_kronecker_one,Matrix.one_mul,Matrix.mul_one]
      using h t
  exact (mul_eq_zero.mp (minimum.hasDerivAt_eq_zero (tilt_derivative M V q))).resolve_left
    two_ne_zero

end Seal

open Restart Channel.Mixing in
theorem balance_from_powers {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {M : Channel.Op (D × D)}
    (hp : (left (M * Mᴴ)).PosSemidef) (hq : (left (Mᴴ * M)).PosSemidef)
    (h : ∀ t : ℝ, normSq M ≤ normSq ((powerAt hp t ⊗ₖ (1 : Channel.Op D)) * M *
      (powerAt hp (-t) ⊗ₖ (1 : Channel.Op D))))
    (k : ∀ t : ℝ, normSq M ≤ normSq ((powerAt hq t ⊗ₖ (1 : Channel.Op D)) * M *
      (powerAt hq (-t) ⊗ₖ (1 : Channel.Op D)))) :
    left (M * Mᴴ) = left (Mᴴ * M) := by
  have ep : realRotate hp.isHermitian.eigenvectorUnitary hp.isHermitian.eigenvalues =
      left (M * Mᴴ) := hp.isHermitian.spectral_theorem.symm
  have eq : realRotate hq.isHermitian.eigenvectorUnitary hq.isHermitian.eigenvalues =
      left (Mᴴ * M) := hq.isHermitian.spectral_theorem.symm
  refine ep.symm.trans ((spectral_eq _ _ _ _ hp.eigenvalues_nonneg hq.eigenvalues_nonneg ?_).trans eq)
  intro r
  rw [ep,eq,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,
    Seal.stationary hp h r,Seal.stationary hq k r,sub_zero]

end Holant.Many
