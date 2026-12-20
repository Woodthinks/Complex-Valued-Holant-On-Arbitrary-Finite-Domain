import Holant.ResidueIntrinsicMoment

/-! Vanishing of mixed moments is the invariant used for reduction.
Only full proper marginals and tests at one position are needed. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {s : Finset I} {j : I}
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (f : Config D → ℂ) (P : ∀ i, Op (D i))

open Quadratic Quadratic.Follows

omit [Fintype I] [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] in
theorem supported (away : ∀ i,i ∉ s → P i = 1) : select P s = P := by
  funext i
  by_cases hi : i ∈ s
  · simp [select,hi]
  · simp [select,hi,away i hi]

theorem vanish_full (h : Ready f) (full : (reduced f (view D s)).PosDef)
    (away : ∀ i,i ∉ s → P i = 1) (zero : ∃ i : s,Matrix.trace (P i) = 0)
    (law : Follows f (dualOf f) (kron P)) : star f ⬝ᵥ (kron P *ᵥ f) = 0 := by
  rw [dual_of_ready h] at law
  have law' : Follows f (star f) (kron (select P s)) := by rw [supported P away]; exact law
  have eq := zero_at_full P full law' zero
  rwa [supported P away] at eq

theorem vanish_independent (h : Ready f) (out : j ∉ s) (dim : 1 < h.ranks.dim j)
    (ind : h.ranks.independent j s) (away : ∀ i,i ∉ insert j s → P i = 1)
    (zero : Matrix.trace (P j) = 0)
    (law : Follows f (dualOf f) (kron (select P {j}))) :
    star f ⬝ᵥ (kron P *ᵥ f) = 0 := by
  rw [dual_of_ready h] at law
  have factor := independent_product f P h out dim ind
  rw [supported P away] at factor
  rw [factor]
  apply mul_eq_zero_of_left
  by_contra nz
  have scalar := eigen_single f P h j (law nz)
  rw [scalar,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at zero
  exact mul_ne_zero nz (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) zero

end Holant.Pauli.Change.Observation
