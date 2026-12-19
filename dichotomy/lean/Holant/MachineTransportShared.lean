import Holant.MachineTransport

/-!
# Transport of the shared matrix units

The transfer on a shared factor is the transposed matrix unit with
a ratio of the two Schmidt amplitudes. The spectator densities cancel,
including when they have nonuniform nonzero weights.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport
open Channel Matrix Center ClassicalSum ClassicalSum.Slice
open scoped Kronecker

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (M : Blocks X Y) (i : Fin M.n) (a d : M.A i)

theorem left_slice (Z : Op Y) :
    M.shared i a d * contraction M.rho Z =
      ∑ v : M.A i, M.read Z i d v • scalar M i d v • spectator M i a v := by
  rw [expanded,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
    · simp only [Matrix.mul_sum,Matrix.mul_smul,matrix_left]
    intro t _ ht
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.mul_smul,Matrix.mul_smul,matrix_left_zero M i i a d t v
      (by simpa using Ne.symm ht),smul_zero,smul_zero]
  intro j _ hj
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Matrix.mul_smul,Matrix.mul_smul,matrix_left_zero M i j a d t v
    (fun he => hj (Sigma.mk.inj he.symm).1),smul_zero,smul_zero]

omit [DecidableEq X] [DecidableEq Y] in
theorem row_zero (Z : Op Y) (j : Fin M.n) (u v : M.A j)
    (h : (⟨j,u⟩ : Tag M) ≠ ⟨i,a⟩) :
    M.read (M.reverse.shared i a d * Z) j u v = 0 := by
  rw [read_as_trace,← Matrix.mul_assoc,matrix_right_zero M.reverse j i v u a d h,
    Matrix.zero_mul,Matrix.trace_zero]

theorem right_slice (Z : Op Y) :
    contraction M.rho (M.reverse.shared i a d * Z) =
      ∑ v : M.A i, M.read Z i d v • scalar M i a v • spectator M i a v := by
  rw [expanded,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [read_as_trace,← Matrix.mul_assoc,matrix_right M.reverse,← read_as_trace]
    intro t _ ht
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [row_zero M i a d Z i t v (by simpa using ht),zero_smul]
  intro j _ hj
  refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun v _ => ?_
  rw [row_zero M i a d Z j t v (fun he => hj (Sigma.mk.inj he).1),zero_smul]

def ratio : ℂ := (M.eta i).coeff d / (M.eta i).coeff a

theorem shared : Push M.rho (M.shared i a d) (ratio M i a d • M.reverse.shared i a d) := by
  apply (tests ..).mpr
  intro Z
  rw [left_slice,Matrix.smul_mul]
  change _ = slicing M.rho _
  rw [map_smul]
  change _ = _ • contraction M.rho _
  rw [right_slice,Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_smul]
  apply congrArg (· • spectator M i a v)
  have hn := (M.eta i).coeff_ne_zero a
  unfold ratio Slice.scalar
  field_simp

end Holant.Pauli.Transport
