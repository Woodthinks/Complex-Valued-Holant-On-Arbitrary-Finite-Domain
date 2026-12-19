import Holant.ChannelFlagUniform

/-!
# Matrix-unit tests for the registered tensor

One and two position trace identities can be checked on elementary
matrices. In particular, all their coefficients can be tested without
dividing by any dimension.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Rigid
open Matrix Finset Controlled
open scoped Classical

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

namespace UnitTest

def pin (K : Type) [Field K] (i : I) (a b : X i) := Axes.axis i (Matrix.single a b (1 : K))

theorem decompose (i : I) (M : Matrix (X i) (X i) K) :
    Axes.axis i M = ∑ a,∑ b,M a b • pin K i a b := by
  ext x y
  simp only [pin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · simp only [Axes.axis_at i _ x y h,Matrix.single_apply]
    simp [ite_and]
  simp [Axes.axis_away i _ x y h]

variable {f d : Word X → K} {c : K}

theorem from_units (i : I)
    (h : ∀ a b,d ⬝ᵥ (pin K i a b *ᵥ f) = c * (if a = b then 1 else 0))
    (M : Matrix (X i) (X i) K) :
    d ⬝ᵥ (Axes.axis i M *ᵥ f) = c * M.trace := by
  rw [decompose]
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,
    h,smul_eq_mul]
  simp [Matrix.trace,Matrix.diag_apply,mul_sum,mul_comm]

theorem from_double (i j : I)
    (h : ∀ a b p q,d ⬝ᵥ (pin K i a b *ᵥ (pin K j p q *ᵥ f)) =
      c * (if a = b then 1 else 0) * (if p = q then 1 else 0))
    (M : Matrix (X i) (X i) K) (N : Matrix (X j) (X j) K) :
    d ⬝ᵥ (Axes.axis i M *ᵥ (Axes.axis j N *ᵥ f)) = c * M.trace * N.trace := by
  rw [mul_right_comm]
  refine from_units i ?_ M
  intro a b
  rw [mul_right_comm,dotProduct_mulVec]
  apply from_units j _ N
  intro p q
  rw [← dotProduct_mulVec,h]

omit [Fintype I] [DecidableEq I] in
theorem pin_trace (i : I) (a b : X i) :
    (Matrix.single a b (1 : K)).trace = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    rw [Matrix.trace_single_eq_same,ite_eq_left rfl]
  rw [Matrix.trace_single_eq_of_ne _ _ _ h,ite_eq_right h]

end UnitTest

end Holant.Channel.Filtration.Rigid
