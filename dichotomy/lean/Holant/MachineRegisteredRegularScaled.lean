import Holant.ChannelFlagScanSpectra

/-! The only nonzero eigenvalue of a scalar multiple of a
quasi-idempotent is its scalar times the quasi-idempotence factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Spectra
open Matrix Pauli
open scoped Classical MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  (P : Channel.Op A) (a c : ℂ) (square : P * P = a • P)
  {Good : ℂ → Prop}

include square in
theorem regular_scaled_quasiIdempotent
    (unit : c * a ≠ 0 → Good (c * a)) :
    Replay.regular Good (c • P) := by
  intro z hz nonzero
  let M : Channel.Op A := c • P
  have eigen : M * M = (c * a) • M := by
    dsimp [M]
    rw [Matrix.smul_mul,Matrix.mul_smul,square,smul_smul,smul_smul,smul_smul]
    congr 1
    ring
  have found := spectrum_sum M (fun _ : Unit => M) (fun _ => c * a)
    (by simp) (fun _ => eigen) hz nonzero
  obtain ⟨_,eq⟩ := found
  exact eq ▸ unit (eq.symm ▸ nonzero)

theorem regular_scaled_idempotent (square : P * P = P)
    (unit : c ≠ 0 → Good c) : Replay.regular Good (c • P) := by
  have h := regular_scaled_quasiIdempotent P 1 c (by simpa using square)
    (Good := Good) (by simpa using unit)
  simpa using h

end Holant.Channel.Filtration.Spectra
