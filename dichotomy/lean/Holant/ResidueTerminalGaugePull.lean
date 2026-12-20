import Holant.MachineTerminalPortRenameGauge

/-! Pull a padded matrix identity back to the actual word coordinates.
The two orientations use the same alphabet bijections and scalar. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix

variable {D K B H A L : Type} [Field K] [Fintype D]
  (words : B ≃ H) (digits : H ≃ A) (read : A ≃ L)
  {c w : K} {P : Matrix A A K} {Q : Matrix B B K}

theorem gaugePullLeft {N : Matrix L D K} {M : Matrix D H K}
    (h : N.submatrix read id * M.submatrix id digits.symm = c • P)
    (r : P.submatrix (digits ∘ words) (digits ∘ words) = w • Q) :
    N.submatrix (words.trans (digits.trans read)) id * M.submatrix id words = (c*w) • Q := by
  have eq := congrArg (fun T => T.submatrix (digits ∘ words) (digits ∘ words)) h
  change _ = c • P.submatrix (digits ∘ words) (digits ∘ words) at eq
  rw [r,smul_smul] at eq
  refine Eq.trans ?_ eq
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Function.comp_apply, id_eq,
    Equiv.trans_apply, Equiv.symm_apply_apply]

theorem gaugePullRight {M : Matrix H D K} {N : Matrix D L K}
    (h : M.submatrix digits.symm id * N.submatrix id read = c • P)
    (r : P.submatrix (digits ∘ words) (digits ∘ words) = w • Q) :
    M.submatrix words id * N.submatrix id (words.trans (digits.trans read)) = (c*w) • Q := by
  have eq := congrArg (fun T => T.submatrix (digits ∘ words) (digits ∘ words)) h
  change _ = c • P.submatrix (digits ∘ words) (digits ∘ words) at eq
  rw [r,smul_smul] at eq
  refine Eq.trans ?_ eq
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Function.comp_apply, id_eq,
    Equiv.trans_apply, Equiv.symm_apply_apply]

omit [Field K] [Fintype D] in
theorem gaugePullPhysicalU (M : Matrix D H K) :
    (M.submatrix id words).submatrix id (words.trans digits).symm = M.submatrix id digits.symm := by
  ext i j
  simp
omit [Field K] [Fintype D] in
theorem gaugePullPhysicalV (M : Matrix H D K) :
    (M.submatrix words id).submatrix (words.trans digits).symm id = M.submatrix digits.symm id := by
  ext i j
  simp
omit [Field K] [Fintype D] in
theorem gaugePullSearchedU (M : Matrix D L K) :
    (M.submatrix id (words.trans (digits.trans read))).submatrix id (words.trans digits).symm =
      M.submatrix id read := by
  ext i j
  simp
omit [Field K] [Fintype D] in
theorem gaugePullSearchedV (M : Matrix L D K) :
    (M.submatrix (words.trans (digits.trans read)) id).submatrix (words.trans digits).symm id =
      M.submatrix read id := by
  ext i j
  simp
end Holant.Oracle.Chart.JointFrame
