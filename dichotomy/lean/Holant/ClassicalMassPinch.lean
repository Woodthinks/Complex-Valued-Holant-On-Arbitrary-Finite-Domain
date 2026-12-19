import Holant.ClassicalMass

/-!
# Dephasing under local projections

Measuring all incidences leaves the sum of the reduced densities
at a given incidence unchanged when its marginal commutes with the
measured sectors. The other incidence projections disappear by
partial_trace trace, including when the active space is proper.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Change.Bundle

variable {X Y J A : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype A]
  [DecidableEq X] [DecidableEq Y] {E : J → Op X}

omit [DecidableEq X] in
theorem partial_trace (L : Op X) (N : Op (X × Y)) :
    trace (L * left N) = trace ((L ⊗ₖ (1 : Op Y)) * N) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,left,Matrix.of_apply,Finset.mul_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.sum_comm]
    simp [Matrix.one_apply]

theorem local_step (h : Sectors E) (b : J) {K : Op Y} (hk : K * K = K)
    (T : Op (X × Y)) :
    let V := E b ⊗ₖ K
    left (V * T * V) = ∑ j, E j * left (V * T) * E j := by
  intro V
  have hu (L : Op X) : trace (L * left (V * T * V)) =
      trace (L * ∑ j, E j * left (V * T) * E j) := by
    rw [partial_trace,← Matrix.mul_assoc,Matrix.trace_mul_comm _ V]
    rw [Matrix.mul_sum,Matrix.trace_sum,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [← Matrix.mul_assoc L _ (E b),Matrix.trace_mul_comm _ (E b),← Matrix.mul_assoc (E b) L,
        ← Matrix.mul_assoc (E b * L),partial_trace]
      unfold V
      simp only [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,hk,Matrix.one_mul]
      rw [Matrix.mul_assoc _ (E b) (E b),h.idem]
    intro j _ hj
    rw [← Matrix.mul_assoc L _ (E j),Matrix.trace_mul_comm _ (E j),← Matrix.mul_assoc,
      ← Matrix.mul_assoc,partial_trace]
    unfold V
    rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_assoc _ (E j) (E b),
      h.orth _ _ hj,Matrix.mul_zero,Matrix.zero_kronecker,Matrix.zero_mul,Matrix.trace_zero]
  ext x y
  simpa only [Matrix.trace_single_mul,one_smul] using hu (Matrix.single y x 1)

theorem collect (h : Sectors E) (p : A → J) (K : A → Op Y) (hk : ∀ a, K a * K a = K a)
    (T : Op (X × Y)) (hs : ∑ a, (E (p a) ⊗ₖ K a) * T = T)
    (hf : (∑ j, E j) * left T = left T) (hc : ∀ j, Commute (left T) (E j)) :
    ∑ a, left ((E (p a) ⊗ₖ K a) * T * (E (p a) ⊗ₖ K a)) = left T := by
  simp only [fun a => local_step h (p a) (hk a) T]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_mul,← Matrix.mul_sum,← left_sum,hs]
  calc
    _ = ∑ j, E j * left T := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_assoc,(hc j).eq,← Matrix.mul_assoc,h.idem]
    _ = _ := by rw [← Matrix.sum_mul,hf]

end Mass

end Holant.Pauli

