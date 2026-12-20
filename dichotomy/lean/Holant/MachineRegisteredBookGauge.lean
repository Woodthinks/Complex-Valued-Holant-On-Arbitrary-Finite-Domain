import Holant.MachineRegisteredBookDiagonal
import Holant.MachineRouteBridgeGauge

set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Holant.Pauli.Change.Coefficients
open Matrix Channel Oracle.Chart Descent
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}

omit [Fintype I] [DecidableEq I] in
theorem slotFrame_inverse (h : ∀ i,D i → ν.Aˣ)
    (B : ∀ i,Op (D i)) (right : ∀ i,C i * B i = 1) :
    ∃ H : ∀ i,Op (D i),∀ i,slotFrame h C i * H i = 1 ∧ H i * slotFrame h C i = 1 := by
  let u (i : I) (x : D i) : ℂˣ := Units.map ν.A.subtype (h i x)
  let M (i : I) := Matrix.diagonal (fun x => (u i x).val)
  let N (i : I) := Matrix.diagonal (fun x => ((u i x)⁻¹ : ℂˣ).val)
  refine ⟨fun i => B i * N i,fun i => ?_⟩
  have dual : M i * N i = 1 := (Oracle.Transfer.diagonal_units_inverse (u i)).2
  have r : slotFrame h C i * (B i * N i) = 1 := by
    change M i * C i * (B i * N i) = 1
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (M i),right i,mul_one,dual]
  exact ⟨r,mul_eq_one_comm.mp r⟩

end Holant.Pauli.Change.Coefficients
