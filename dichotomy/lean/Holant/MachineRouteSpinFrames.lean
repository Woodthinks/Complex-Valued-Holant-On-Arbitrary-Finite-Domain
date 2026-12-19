import Holant.MachineRouteAdjointTrace
import Holant.MachineCycleStock
import Holant.MachineRegisterChains

/-! Rectangular spin frames induce reciprocal frames on its matrix
carrier. The support on the smaller carrier is the conjugation by
the spin support, even when the small matrices use zero padding. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {K X Y : Type} [Field K] [Fintype X] [Fintype Y]

theorem conjugation_eq_pair {X : Type} (M N : Matrix X X K) : C M N = M ⊗ₖ Nᵀ :=
  Matrix.ext fun _ _ => rfl

omit [Fintype X] in
theorem adjoint_support (u : Matrix Y X K) (v : Matrix X Y K) (P : Matrix X X K)
    (h : v * u = P) : (v ⊗ₖ uᵀ) * (u ⊗ₖ vᵀ) = C P P := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.transpose_mul,h,conjugation_eq_pair]

omit [Fintype Y] in
theorem adjoint_spin_frame (u : Matrix Y X K) (v : Matrix X Y K)
    (u' : Matrix Y X K) (v' : Matrix X Y K) (M N : Matrix X X K) :
    (u ⊗ₖ vᵀ) * C M N * (v' ⊗ₖ u'ᵀ) = C (u * M * v') (u' * N * v) := by
  rw [conjugation_eq_pair,conjugation_eq_pair,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc vᵀ Nᵀ u'ᵀ]

variable [DecidableEq X] [DecidableEq Y] {π : Descent.Place K} {z : ℂ} {E : Set ℂ} {n : ℕ}

theorem spin_frame_trace_nonzero (P M N : Fin (n+1) → Matrix X X K)
    (T : Fin (n+1) → Matrix (Y × Y) (Y × Y) K)
    (u : Fin (n+1) → Matrix Y X K) (v : Fin (n+1) → Matrix X Y K)
    (pair : ∀ i, Pure (P i) (P (finRotate _ i)) (M i) (N i))
    (reciprocal : ∀ i, v i * u i = P i)
    (fit : ∀ i, ∃ c : K, c ≠ 0 ∧ T i = c •
      C (u i * M i * v (finRotate _ i)) (u (finRotate _ i) * N i * v i))
    (primal : Scalar π z (List.ofFn M).prod.trace)
    (dual : Scalar π (star z) (List.ofFn N).reverse.prod.trace)
    (avoid : π.Avoids E) (hz : z ∈ E) (hdual : star z ∈ E) :
    (List.ofFn T).prod.trace ≠ 0 ↔ (List.ofFn M).prod.trace ≠ 0 := by
  refine projective_adjoint_carrier_nonzero P M N T (fun i => u i ⊗ₖ (v i)ᵀ)
    (fun i => v i ⊗ₖ (u i)ᵀ) pair (fun i => adjoint_support _ _ _ (reciprocal i)) ?_
    primal dual avoid hz hdual
  intro i
  simpa only [adjoint_spin_frame] using fit i

end Holant.Oracle.Chart.Transfer

namespace Holant.Oracle.Tour.Guide

open Matrix ClassicalSum.Cycle

theorem trace_map_ring {K L : Type} [Field K] [Field L] {n d : ℕ}
    (j : K →+* L) (M : End n → Matrix (Fin d) (Fin d) K) (p : Path n) :
    trace (fun s => (M s).map j) p = j (trace M p) := by
  let w : Walk K := ⟨d,p.steps,M ∘ p.position⟩
  change (w.change j).value = j w.value
  rw [Walk.value_correct,Walk.change_contraction,← Walk.value_correct]

end Holant.Oracle.Tour.Guide
