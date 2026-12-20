import Holant.MachineRouteIncidences
import Holant.MachineScanBootstrap

/-! A formal slot address reads the same wire book entry independently
of its orientation and independent of the selected slot number. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Channel.Filtration.Data.InputData
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  (data : InputData enc S) {a : ℕ} {s : ∀ x,End ((S x).formalSize a)}
  (read : Tape enc (fun _ => endCode) s)

include data read

theorem formal_wire : Read enc (fun x => (S x).wires) (fun x => (S x).formalWire (s x)) :=
  Book.at_slot data.wires (fun x => (finProdFinEquiv.symm (s x).1).1)
    (read.fst.finite.div (.const _ a))

theorem formal_head : Computes enc
    (fun x => (wireIndex S).inspect enc (⟨x,(S x).formalWire (s x)⟩ : Σ y,(S y).C)) :=
  (wireIndex S).call (.identity _) (Book.listed data.wires (data.formal_wire read))

end Holant.Channel.Filtration.Data.InputData
