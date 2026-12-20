import Holant.MachineTerminalCanonicalGauge

/-! Removing the physical per-slot rotations from a rectangular
sector frame keeps every canonical slot projector unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (U : Matrix D (Word A) K) (V : Matrix (Word A) D K)
  (X Z : ∀ i,Matrix (A i) (A i) K)
  (xz : ∀ i,X i * Z i = 1) (zx : ∀ i,Z i * X i = 1)
  (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0)

include xz zx unit in
omit [∀ (i : I), Nonempty (A i)] in
theorem product_frame_slot (i : I) :
    stack (U * kron X) (kron Z * V) * canonicalSlot (A:=A) (K:=K) i *
        stack (kron Z * V) (U * kron X) =
      stack U V * canonicalSlot (A:=A) (K:=K) i * stack V U := by
  rw [show stack (U * kron X) (kron Z * V) = stack U V * stack (kron X) (kron Z) from by
      rw [stack_mul],
    show stack (kron Z * V) (U * kron X) = stack (kron Z) (kron X) * stack V U from by
      rw [stack_mul]]
  simpa only [Matrix.mul_assoc] using
    congrArg (fun M => stack U V * M * stack V U)
      (canonicalSlot_product_invariant X Z xz zx unit i)

end Holant.Oracle.Chart.JointFrame
