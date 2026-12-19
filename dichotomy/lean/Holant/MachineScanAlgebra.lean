import Holant.MachineScanProjection
import Holant.TraceSemisimple

/-! The linear transport equations on an active incidence recover a
semisimple matrix algebra when the trace certificate holds. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field K]
  {F : Matrix (X × Y) Z K}

private theorem supported_one : Supported F 1 1 :=
  ⟨Matrix.mul_one _,1,rfl⟩

private theorem supported_mul {U V : Matrix X X K} (hU : Supported F 1 U) (hV : Supported F 1 V) :
    Supported F 1 (U * V) := by
  obtain ⟨_,A,hA⟩ := hU
  obtain ⟨_,B,hB⟩ := hV
  let I := (1 : Matrix X X K)
  let J := (1 : Matrix Y Y K)
  refine ⟨Matrix.mul_one _, B * A, ?_⟩
  change ((U * V) ⊗ₖ J) * F = (I ⊗ₖ (B * A)) * F
  have hc : (U ⊗ₖ J) * (I ⊗ₖ B) = (I ⊗ₖ B) * (U ⊗ₖ J) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [I,J]
  calc
    _ = (U ⊗ₖ J) * ((V ⊗ₖ J) * F) := by rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      show J * J = J from Matrix.mul_one J]
    _ = (I ⊗ₖ B) * ((U ⊗ₖ J) * F) := by rw [hB, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
    _ = _ := by rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      show I * I = I from Matrix.mul_one I]

def transportAlgebra (F : Matrix (X × Y) Z K) : Subalgebra K (Matrix X X K) where
  carrier := {U | Supported F 1 U}
  mul_mem' := supported_mul
  one_mem' := supported_one
  add_mem' := supported_add
  zero_mem' := supported_zero
  algebraMap_mem' c := by
    change Supported F 1 (algebraMap K (Matrix X X K) c)
    rw [Algebra.algebraMap_eq_smul_one]
    exact supported_smul supported_one c

theorem transport_trace {Q : Matrix (X × X) (X × X) K}
    (h : Projection (Supported F 1) Q) : TraceRegular (transportAlgebra F) := by
  intro U hU hu
  have e : Fits (Supported F 1) 0 U := ⟨hU, fun V hV => by
    rw [Matrix.zero_mul, Matrix.trace_zero]
    exact hu V hV⟩
  have z : Fits (Supported F 1) 0 0 := ⟨supported_zero, fun _ _ => rfl⟩
  exact ((h _ _).mp e).trans ((h _ _).mp z).symm

variable [Fintype Z] {G : Matrix Z (X × Y) K} {T : Matrix X X K}
  {Q : Matrix (X × X) (X × X) K}

theorem Record.transport_semisimple (h : Record F G T 1 Q) :
    IsSemisimpleRing (transportAlgebra F) :=
  (transport_trace h.projected).semisimple

theorem Record.transport_blocks [IsAlgClosed K] (h : Record F G T 1 Q) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (transportAlgebra F ≃ₐ[K] ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :=
  (transport_trace h.projected).blocks

end Holant.Oracle.Chart.Transfer
