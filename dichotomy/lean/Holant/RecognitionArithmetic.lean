import Holant.RecognitionBasis
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! Correctness of signed coordinate arithmetic. The table relations
also imply that all input coordinates lie in a finite-dimensional
rational subalgebra of the complex numbers. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Recognition

variable {ι : Type} {t : Tables ι} {b : Fin t.n → ℂ} {x : ι → ℂ}

theorem Presents.decode_product (h : Presents t b x) (u v : Fin t.n → ℤ) :
    decode b (product t u v) = (t.denom : ℂ) * (decode b u * decode b v) := by
  calc
    decode b (product t u v) =
        ∑ i, ∑ j, (u i : ℂ) * (v j : ℂ) * decode b (t.prod i j) := by
      simp only [decode, product, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    _ = _ := by
      simp_rw [h.prod]
      unfold decode
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ac_rfl

private theorem rational_combination {n : ℕ} (c : Fin n → ℂ) (u : Fin n → ℤ) :
    ∑ i, (u i : ℚ) • c i = decode c u := by
  simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast, decode]

theorem Presents.zero_iff (h : Presents t b x) (u : Fin t.n → ℤ) :
    decode b u = 0 ↔ ∀ i, u i = 0 := by
  constructor
  · intro hu i
    have e := (Fintype.linearIndependent_iff.mp h.independent)
      (fun j => (u j : ℚ)) ((rational_combination b u).trans hu) i
    exact Int.cast_eq_zero.mp e
  · intro hu
    simp [decode, hu]

theorem Presents.algebraic (h : Presents t b x) (i : ι) : IsAlgebraic ℚ (x i) := by
  let V := Submodule.span ℚ (Set.range b)
  have inside (z : ℂ) (u : Fin t.n → ℤ) (e : decode b u = (t.denom : ℂ) * z) : z ∈ V := by
    have hv : decode b u ∈ V :=
      (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨_, rational_combination b u⟩
    have hd : (t.denom : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h.denom_ne
    have hv' := V.smul_mem ((t.denom : ℚ)⁻¹) hv
    rw [Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_intCast, e, ← mul_assoc,
      inv_mul_cancel₀ hd, one_mul] at hv'
    exact hv'
  have one : (1 : ℂ) ∈ V := inside 1 t.unit (by rw [h.unit, mul_one])
  have mul : V * V ≤ V := by
    unfold V
    rw [Submodule.span_mul_span, Submodule.span_le, Set.mul_subset_iff]
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    exact inside _ _ (h.prod j k)
  let A := V.toSubalgebra one (fun _ _ ha hb => mul (Submodule.mul_mem_mul ha hb))
  let _ : FiniteDimensional ℚ A := FiniteDimensional.span_of_finite ℚ (Set.finite_range b)
  exact IsAlgebraic.algHom A.val (IsAlgebraic.of_finite ℚ (⟨x i, inside _ _ (h.coord i)⟩ : A))

end Holant.Oracle.Recognition
