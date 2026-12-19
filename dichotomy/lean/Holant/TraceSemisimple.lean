import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! A recovered matrix algebra with a self-transpose trace projection
is semisimple over the residue field. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix

variable {D K : Type} [Field K] [Fintype D] [DecidableEq D]

/-- Nondegeneracy of the trace from the given matrix representation. -/
def TraceRegular (A : Subalgebra K (Matrix D D K)) : Prop :=
  ∀ U ∈ A, (∀ V ∈ A, (U * V).trace = 0) → U = 0

theorem TraceRegular.of_projection (A : Subalgebra K (Matrix D D K))
    (E : Matrix D D K → Matrix D D K) (hmem : ∀ U, E U ∈ A)
    (hfix : ∀ U ∈ A, E U = U)
    (hs : ∀ U V, (E U * V).trace = (U * E V).trace) :
    TraceRegular A := by
  intro U hU h
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro V
  rw [Matrix.zero_mul, Matrix.trace_zero, ← hfix U hU, hs]
  exact h (E V) (hmem V)

theorem TraceRegular.semisimple {A : Subalgebra K (Matrix D D K)} (h : TraceRegular A) :
    IsSemisimpleRing A := by
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  apply le_antisymm _ bot_le
  intro U hU
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  have hnil (V : A) : IsNilpotent (U * V) := by
    have hUV : U * V ∈ Ideal.jacobson (⊥ : Ideal A) := (Ideal.jacobson _).mul_mem_right V
      (Ideal.jacobson_bot (R := A) ▸ hU)
    have hp := Ideal.pow_mem_pow hUV n
    rw [hn] at hp
    exact ⟨n, hp⟩
  change U = 0
  apply Subtype.ext
  apply h U.val U.property
  intro V hV
  have hnV := (hnil ⟨V,hV⟩).map A.val
  exact (Matrix.isNilpotent_trace_of_isNilpotent hnV).eq_zero

/-- Each simple factor over the algebraic closure is a full matrix
algebra over that field. -/
theorem TraceRegular.blocks [IsAlgClosed K] {A : Subalgebra K (Matrix D D K)}
    (h : TraceRegular A) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) := by
  let : IsSemisimpleRing A := h.semisimple
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K A

end Holant.Oracle.Chart.Transfer
