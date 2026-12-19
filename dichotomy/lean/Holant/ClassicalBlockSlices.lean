import Holant.ClassicalCommuting

/-!
# A chosen right selector reads all shared units

Projecting to one left block selects precisely its matrix entries.
Whenever the right selector has nonzero mass in that block, every
weighted matrix unit of the shared left factor lies in the image.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open MatchedSpace ClassicalSum.Slice

variable {X Y : Type} [Fintype X] [Fintype Y] (M : Blocks X Y)

theorem project_spectator (i j : Fin M.n) (a d : M.A j) :
    block M i * spectator M j a d = if j = i then spectator M j a d else 0 := by
  rw [block,spectator,Matrix.mul_sum]
  simp only [Matrix.mul_smul,Frame.diagonal_mul]
  by_cases h : j = i
  · subst i
    simp only [↓reduceIte,one_smul]
  simp only [h,↓reduceIte,zero_smul,smul_zero,Finset.sum_const_zero]

variable [DecidableEq X] [DecidableEq Y]

theorem block_slices (D : Op Y) (i : Fin M.n) :
    block M i * contraction M.rho D =
      ∑ a : M.A i, ∑ d : M.A i, M.read D i a d •
        Slice.scalar M i a d • spectator M i a d := by
  rw [expanded,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [Matrix.mul_sum,Matrix.mul_smul,project_spectator,↓reduceIte]
  intro j _ hj
  simp only [Matrix.mul_sum,Matrix.mul_smul,project_spectator,hj,↓reduceIte,
    smul_zero,Finset.sum_const_zero]

variable {M} {Q : Op Y}

theorem read_ne (h : Commutes M Q) (i : Fin M.n)
    (hl : block M i * contraction M.rho Q ≠ 0) (b : M.A i) : M.read Q i b b ≠ 0 := by
  intro hz
  apply hl
  rw [block_slices]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun d _ => ?_
  by_cases ha : a = d
  · subst d
    rw [equi_read h i a b,hz,zero_smul]
  rw [off_read h i a d ha,zero_smul]

theorem extract (h : Commutes M Q) (i : Fin M.n) (a d : M.A i) :
    contraction M.rho (Q * M.reverse.shared i a d) =
      M.read Q i d d • Slice.scalar M i a d • spectator M i a d := by
  rw [expanded,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _),shared_read h]
      intro v _ hv
      rw [shared_zero h _ _ _ _ _ _ (.inl (by simpa using Ne.symm hv)),zero_smul]
    intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [shared_zero h _ _ _ _ _ _ (.inr (by simpa using hu)),zero_smul]
  intro j _ hj
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  rw [shared_zero h _ _ _ _ _ _ (.inr (fun he => hj (Sigma.mk.inj he).1)),zero_smul]

end Center

end Holant.Pauli

