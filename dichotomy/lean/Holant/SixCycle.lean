import Holant.SixTriangle

/-! The three marginals of a purified block family use the same
three frames, with the indicated order of the two indices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}

variable [Fintype X] [Fintype Y] [Fintype Z]


def cycle (G : Matrix (X × Y) Z ℂ) : Matrix (Z × X) Y ℂ :=
  Matrix.of fun x y => G (x.2,y) x.1

namespace Triangle
variable (T : Triangle X Y Z a b c)

abbrev rotated : Triangle Z X Y b c a :=
  ⟨T.p,T.B,T.C,T.A,T.U,turn T.L,turn T.R⟩

theorem turn_vec (F : Frame X (Arms a b)) (i : Fin n) (u : Fin (a i)) (v : Fin (b i)) :
    (turn F).vec ⟨i,v,u⟩ = F.vec ⟨i,u,v⟩ := rfl

theorem ket_cycle : cycle T.ket = T.rotated.ket := by
  ext ⟨z,x⟩ y
  simp only [cycle,ket,Matrix.mul_apply,Blocks.slice,Blocks.kraus,Matrix.of_apply,
    Frame.columnsMatrix,Matrix.transpose_apply,xy,rotated,turn_vec,Blocks.A,Blocks.B,Blocks.C,Blocks.BC,
    Fintype.sum_sigma,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  refine Eq.trans (b := ∑ j : Fin (a i), ∑ l : Fin (b i),
    T.p.coeff i * (T.B i).coeff l * (T.C i).coeff k * (T.A i).coeff j *
      T.L.vec (arm i j l) x * T.R.vec (arm i j k) y * T.U.vec (arm i l k) z) ?_ ?_
  · symm
    exact Finset.sum_comm
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem ket_yx :
    T.xy.rho.submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X) = T.yx.rho := by
  ext ⟨y,x⟩ ⟨v,u⟩
  simp only [Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,Blocks.rho,choi,
    Matrix.of_apply,xy,yx,Fintype.sum_sigma,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  congr 1
  · simp only [Blocks.kraus,Matrix.of_apply]
    apply sum_congr rfl
    intros
    ring
  congr 1
  simp only [Blocks.kraus,Matrix.of_apply]
  apply sum_congr rfl
  intros
  ring

theorem ket_zx : cycle T.ket * (cycle T.ket)ᴴ = T.zx.rho := by
  rw [ket_cycle,ket_gram]

end Triangle
end Holant.Six
