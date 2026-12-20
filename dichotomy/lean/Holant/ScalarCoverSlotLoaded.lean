import Holant.MachineTerminalFibreValidity
import Holant.ScalarCoverSlotGlobal
import Holant.MachineFibreLoadLive
import Holant.MachineRegisteredFibreSupport

/-! An actual live register is supported by the same native rows
whenever the paired changes agree on the two ends of each wire. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Matrix Oracle.Chart.Weyl
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {K L : Type} [Field K] [Field L] [Algebra K L] (B : Fibre K)

theorem loaded_native (tiles : ∀ v,TerminalComparison B L v)
    (joint : globalAction B.reg.p (D:=B.reg.D) (fun v => (tiles v).slot) (fun v => (tiles v).unslot))
    (live : B.LoadLive) :
    eval B.reg.p (D:=B.reg.D) (fun v => (tiles v).registered) ≠ 0 := by
  obtain ⟨z,valid,active⟩ := live
  exact (contraction_global B.reg.p (D:=B.reg.D) (fun v => (tiles v).slot) (fun v => (tiles v).unslot)
    (fun v => (tiles v).slot_inv) joint (fun v => (tiles v).registered)
    (fun v => (tiles v).scalar) (fun v => (tiles v).scalar_live)).mp
      ((B.load_support (algebraMap K L) z (fun v => (tiles v).localFactor.registered)
        (fun v => (tiles v).localFactor.pure) (fun v => (tiles v).localFactor.factor) valid).mp active)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
