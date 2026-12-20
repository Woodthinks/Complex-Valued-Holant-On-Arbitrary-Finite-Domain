import Holant.ResidueTerminalGaugePull

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix

theorem gauge_pull_projects {K D A B R L : Type} [Field K] [Fintype D]
    [Fintype A] [Fintype B] [Fintype R] [Fintype L]
    [DecidableEq B] [DecidableEq R]
    (words : B ≃ A) (digits : A ≃ R) (read : R ≃ L)
    (U : Matrix D A K) (V : Matrix A D K) (Y : Matrix D L K) (Z : Matrix L D K)
    (h : Y.submatrix id read * Z.submatrix read id =
      U.submatrix id digits.symm * V.submatrix digits.symm id)
    (inv : Z.submatrix read id * Y.submatrix id read = 1) :
    let e := words.trans (digits.trans read)
    Y.submatrix id e * Z.submatrix e id = U.submatrix id words * V.submatrix words id ∧
      Z.submatrix e id * Y.submatrix id e = 1 := by
  constructor
  · rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv] at h ⊢
    exact h
  · have eq := congrArg (fun (T : Matrix R R K) =>
      T.submatrix (words.trans digits) (words.trans digits)) inv
    rw [Matrix.submatrix_one_equiv] at eq
    refine Eq.trans ?_ eq
    ext i j
    rfl

end Holant.Oracle.Modular.TerminalProjectors
