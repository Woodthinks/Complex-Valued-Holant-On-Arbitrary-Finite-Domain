import Holant.ClassicalPeriodInverse
import Holant.ChannelExpansion

/-! A supported spectral power of a positive scalar on each occupied
block is computed block by block, including inverse square roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Channel

open Matrix Gauge Corners
open scoped Classical ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem rotateDiagonal_const (U : Rot X) (d : ℂ) :
    rotateDiagonal U (fun _ => d) = d • (1 : Op X) := by
  have h : (fun _ : X => d) = d • (1 : X → ℂ) := by funext x; simp
  rw [h,rotateDiagonal_smul,rotateDiagonal_one]

theorem powerAt_eigenmatrix {A E : Op X} (hA : A.PosSemidef) {c : ℂ}
    (h : A * E = c • E) (t : ℝ) : powerAt hA t * E = powerSpecialization t c • E := by
  let U := hA.isHermitian.eigenvectorUnitary
  let p : X → ℂ := fun i => hA.isHermitian.eigenvalues i
  have hu : rotateDiagonal U p = A := hA.isHermitian.spectral_theorem.symm
  have hh : rotateDiagonal U p * E = E * rotateDiagonal U (fun _ => c) := by
    rw [hu,rotateDiagonal_const,Matrix.mul_smul,Matrix.mul_one,h]
  have he := rotated_intertwine U U p (fun _ => c) (powerSpecialization t) hh
  change rotateDiagonal U (powerSpecialization t ∘ p) * E =
    E * rotateDiagonal U (fun _ => powerSpecialization t c) at he
  rw [rotateDiagonal_const,Matrix.mul_smul,Matrix.mul_one] at he
  have e : powerSpecialization t ∘ p = fun i =>
      if hA.isHermitian.eigenvalues i = 0 then (0 : ℂ) else (hA.isHermitian.eigenvalues i ^ t : ℝ) := by
    funext i
    exact powerSpecialization_real t (hA.eigenvalues_nonneg i)
  rw [e] at he
  exact he

end Holant.Channel

namespace Holant.Pauli.Display

open Matrix Holant.Channel Conditional
open scoped Classical ComplexOrder

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] {E : J → Op X}

theorem diag_power (hE : Sectors E) {d : J → ℂ} (hd : ∀ j, 0 < d j) (t : ℝ) :
    powerAt (diag_pos hE (fun j => (hd j).le)) t = diag E (fun j => powerSpecialization t (d j)) := by
  let A := diag E d
  let hA : A.PosSemidef := diag_pos hE (fun j => (hd j).le)
  have hsum : powerAt hA t * (∑ j, E j) = powerAt hA t := by
    have he : powerAt hA 0 = ∑ j, E j := (diag_zero hE hd).trans (diag_one E)
    rw [← he,powerAt_mul,add_zero]
  have he (j : J) : A * E j = d j • E j := by
    unfold A diag
    exact Route.block_reverse hE hE.idem j
  change powerAt hA t = _
  rw [← hsum]
  simp only [Matrix.mul_sum,diag,powerAt_eigenmatrix hA (he _) t]

end Holant.Pauli.Display
