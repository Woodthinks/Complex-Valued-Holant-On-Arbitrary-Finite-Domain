import Holant.ResidueTerminalMaskSlotAlong
import Holant.MachineTerminalNativeSlotGauge

/-! A raw physical slot in its playback frame and a numeric mask slot
have the same integral lift after the native row gauge is applied. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Descent Channel.Filtration.Controlled Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Field K] {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (ν : Place K)

omit [Fintype D] [∀ (i : I), Nonempty (A i)] in
/-- The same h supplies the physical row gauge and the two numeric
slot matrices. The product rowFrame cancels before specialization. -/
theorem raw_native_mask_along (e : JointFrame.Word A ↪ D) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0)
    (h : A i → ν.Aˣ) (X Y : Matrix (A i) (A i) ℂ) (inverse : X * Y = 1) :
    let U := JointFrame.stack (inc ℂ e) (inc ℂ e)ᵀ * slotEmbedding (K := ℂ) (A := A) i
    let V := slotReadback (A := A) (K := ℂ) i * JointFrame.stack (inc ℂ e)ᵀ (inc ℂ e)
    let R := JointFrame.stack (inc K e) (inc K e)ᵀ * slotEmbedding (K := K) (A := A) i
    let S := slotReadback (A := A) (K := K) i * JointFrame.stack (inc K e)ᵀ (inc K e)
    let H := Matrix.diagonal (fun x => ν.A.subtype (h x).val)
    let H' := Matrix.diagonal (fun x => ν.A.subtype ((h x)⁻¹).val)
    let Q := Matrix.diagonal (fun x => ν.reduce (h x).val)
    let Q' := Matrix.diagonal (fun x => ν.reduce ((h x)⁻¹).val)
    Along ν ((U * JointFrame.stack X Y) * JointFrame.stack (Y * H') (H * X)) (R * JointFrame.stack Q' Q) ∧
      Along ν (JointFrame.stack (H * X) (Y * H') * (JointFrame.stack Y X * V)) (JointFrame.stack Q Q' * S) := by
  dsimp only
  rw [native_slot_gauge_forward _ X Y _ _ inverse,
    native_slot_gauge_backward _ X Y _ _ inverse]
  exact mask_slot_native_unit ν e i unit h

end Holant.Oracle.Chart.Transfer.Along
