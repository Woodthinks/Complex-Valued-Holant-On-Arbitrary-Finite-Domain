import Holant.ClassicalJoint

/-!
# Matrix entries with a commuting right selector

A selector commuting with the weighted spectator matrix units has
scalar partial trace on each shared factor. Multiplying the selector
by a right matrix unit then reads exactly one weighted left unit.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open ClassicalSum.Slice

variable {X Y : Type} [Fintype X] [Fintype Y] (M : Blocks X Y)

theorem matrix_left (i : Fin M.n) (a d t : M.A i) :
    M.shared i a d * spectator M i d t = spectator M i a t := by
  rw [Blocks.shared,spectator,Matrix.sum_mul,spectator]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
    Matrix.mul_smul,Frame.unit_mul,ite_eq_left rfl]
  intro c _ hc
  have hn : (⟨i,d,b⟩ : M.AB) ≠ ⟨i,d,c⟩ := by simpa using Ne.symm hc
  rw [Matrix.mul_smul,Frame.unit_mul,ite_eq_right hn,smul_zero]

theorem matrix_right (i : Fin M.n) (a d t : M.A i) :
    spectator M i a d * M.shared i d t = spectator M i a t := by
  rw [Blocks.shared,spectator,Matrix.sum_mul,spectator]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
    Matrix.smul_mul,Frame.unit_mul,ite_eq_left rfl]
  intro c _ hc
  have hn : (⟨i,d,b⟩ : M.AB) ≠ ⟨i,d,c⟩ := by simpa using Ne.symm hc
  rw [Matrix.smul_mul,Frame.unit_mul,ite_eq_right hn,smul_zero]

theorem matrix_left_zero (i j : Fin M.n) (a d : M.A i) (u v : M.A j)
    (h : (⟨i,d⟩ : Tag M) ≠ ⟨j,u⟩) :
    M.shared i a d * spectator M j u v = 0 := by
  rw [Blocks.shared,spectator,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hn : (⟨i,d,b⟩ : M.AB) ≠ ⟨j,u,c⟩ :=
    fun he => h (congrArg (fun z : M.AB => (⟨z.1,z.2.1⟩ : Tag M)) he)
  rw [Matrix.mul_smul,Frame.unit_mul,ite_eq_right hn,smul_zero]

theorem matrix_right_zero (i j : Fin M.n) (a d : M.A i) (u v : M.A j)
    (h : (⟨i,d⟩ : Tag M) ≠ ⟨j,u⟩) :
    spectator M i a d * M.shared j u v = 0 := by
  rw [Blocks.shared,spectator,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hn : (⟨i,d,b⟩ : M.AB) ≠ ⟨j,u,c⟩ :=
    fun he => h (congrArg (fun z : M.AB => (⟨z.1,z.2.1⟩ : Tag M)) he)
  rw [Matrix.smul_mul,Frame.unit_mul,ite_eq_right hn,smul_zero]

theorem read_as_trace (D : Op Y) (i : Fin M.n) (a d : M.A i) :
    M.read D i a d = trace (spectator M.reverse i d a * D) := by
  simp only [spectator,Matrix.sum_mul,Matrix.trace_sum,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,Blocks.read]

variable {M} {Q : Op Y}

def Commutes (M : Blocks X Y) (Q : Op Y) :=
  ∀ i a d, Q * spectator M.reverse i a d = spectator M.reverse i a d * Q

theorem equi_read (h : Commutes M Q) (i : Fin M.n) (a d : M.A i) :
    M.read Q i a a = M.read Q i d d := by
  rw [read_as_trace,read_as_trace,← matrix_left M.reverse i a d a,
    Matrix.mul_assoc,Matrix.trace_mul_comm,← h,Matrix.mul_assoc,
    matrix_right,Matrix.trace_mul_comm]

theorem off_read (h : Commutes M Q) (i : Fin M.n) (a d : M.A i) (ha : a ≠ d) :
    M.read Q i a d = 0 := by
  rw [read_as_trace,← matrix_left M.reverse i d d a,Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← h,Matrix.mul_assoc,
    matrix_right_zero _ _ _ _ _ _ _ (by simpa using ha),Matrix.mul_zero,Matrix.trace_zero]

theorem shared_zero (h : Commutes M Q) (i j : Fin M.n) (a d : M.A i)
    (u v : M.A j) (hn : (⟨i,d⟩ : Tag M) ≠ ⟨j,v⟩ ∨ (⟨j,u⟩ : Tag M) ≠ ⟨i,a⟩) :
    M.read (Q * M.reverse.shared i a d) j u v = 0 := by
  rw [read_as_trace]
  cases hn with
  | inl hl =>
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
      matrix_left_zero M.reverse i j a d v u hl,Matrix.zero_mul,Matrix.trace_zero]
  | inr hr =>
    rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc,matrix_right_zero M.reverse j i v u a d hr,
      Matrix.mul_zero,Matrix.trace_zero]

theorem shared_read (h : Commutes M Q) (i : Fin M.n) (a d : M.A i) :
    M.read (Q * M.reverse.shared i a d) i a d = M.read Q i d d := by
  rw [read_as_trace,← Matrix.mul_assoc,← h,Matrix.mul_assoc,matrix_right,Matrix.trace_mul_comm,
    ← read_as_trace]

end Center

end Holant.Pauli

