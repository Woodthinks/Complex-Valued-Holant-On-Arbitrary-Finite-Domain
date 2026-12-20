import Holant.MachineRoutePairingTrace

/-! Independent invertible coordinate weights conjugate a two-slot
primal-dual density; all spectator weights cancel in its contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix
open scoped Classical Kronecker

variable {K X Y R : Type} [Field K] [Fintype X] [Fintype Y] [Fintype R]
  (a : X → Kˣ) (b : Y → Kˣ) (s : R → Kˣ)
  (f g : Matrix (X × Y) R K)

def weightedPrimal : Matrix (X × Y) R K := fun q t =>
  (a q.1 : K) * (b q.2 : K) * (s t : K) * f q t

def weightedDual : Matrix R (X × Y) K := fun t q =>
  ((a q.1)⁻¹ : K) * ((b q.2)⁻¹ : K) * ((s t)⁻¹ : K) * g q t

omit [Fintype X] [Fintype Y] in
/-- The dual uses the inverse of each weight, so only the two exposed
coordinates survive the spectator sum. -/
theorem weighted_density (q r : X × Y) :
    (weightedPrimal a b s f * weightedDual a b s g) q r =
      ((a q.1 : K) * (b q.2 : K)) * (f * gᵀ) q r *
        (((a r.1)⁻¹ : K) * ((b r.2)⁻¹ : K)) := by
  simp only [Matrix.mul_apply,weightedPrimal,weightedDual,Matrix.transpose_apply]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have cancel : (s t : K) * ((s t)⁻¹ : K) = 1 := mul_inv_cancel₀ (s t).ne_zero
  calc
    ((a q.1 : K) * (b q.2 : K) * (s t : K) * f q t) *
        (((a r.1)⁻¹ : K) * ((b r.2)⁻¹ : K) * ((s t)⁻¹ : K) * g r t) =
      (((a q.1 : K) * (b q.2 : K)) * (f q t * g r t) *
        (((a r.1)⁻¹ : K) * ((b r.2)⁻¹ : K))) *
          ((s t : K) * ((s t)⁻¹ : K)) := by ring
    _ = _ := by rw [cancel,mul_one]

end Holant.Oracle.Transfer

namespace Holant.Oracle.Transfer
open Matrix
open scoped Classical Kronecker

variable {K X Y R : Type} [Field K] [Fintype X] [Fintype Y] [Fintype R]
  [DecidableEq X] [DecidableEq Y]
  (a : X → Kˣ) (b : Y → Kˣ) (s : R → Kˣ)
  (f g : Matrix (X × Y) R K)

def weightedLeft (P : Matrix X X K) : Matrix X X K :=
  Matrix.diagonal (fun i => (a i : K)) * P * Matrix.diagonal (fun i => ((a i)⁻¹ : K))

def weightedRight (Q : Matrix Y Y K) : Matrix Y Y K :=
  Matrix.diagonal (fun i => ((b i)⁻¹ : K)) * Q * Matrix.diagonal (fun i => (b i : K))

theorem weighted_product_density (P : Matrix X X K) (Q : Matrix Y Y K) (c : K)
    (eq : f * gᵀ = c • (P ⊗ₖ Qᵀ)) :
    weightedPrimal a b s f * weightedDual a b s g =
      c • (weightedLeft a P ⊗ₖ (weightedRight b Q)ᵀ) := by
  ext q r
  rw [weighted_density,eq]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,Matrix.transpose_apply]
  simp only [weightedLeft,weightedRight,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

end Holant.Oracle.Transfer
