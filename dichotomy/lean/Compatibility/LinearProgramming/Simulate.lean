import Holant.MachineTM2Run
import CountingLP.Holant.Complexity.BinaryCompose.OutputBound

/-!
# Calling binary machines from CountingLib

A computation on an upstream encoding can run as a clean subroutine of
a Holant oracle program. All time and size bounds come from the original
computation and the checked TM2 translation.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Compatibility
open Computability Turing Complexity.BinaryCompose
variable {X Y : Type} {a : Encoding X Bool} {b : Encoding Y Bool} {f : X → Y}

theorem executes (w : Computes a b f) (x : X) :
    Oracle.TM.Executes w.machine.program w.machine.main w.machine.initial w.machine.input
      w.machine.output (a.encode x) (b.encode (f x)) (w.time.eval (a.encode x).length) := by
  refine ⟨(w.outputs x).steps,(w.outputs x).steps_le_m,?_⟩
  have h := (w.outputs x).evals_in_steps
  let t := (w.outputs x).steps
  change (fun c : Option w.machine.computer.Cfg => c.bind w.machine.computer.step)^[t]
    (some (initList w.machine.computer (a.encode x))) =
      some (haltList w.machine.computer (b.encode (f x))) at h
  rw [w.machine.init_eq,w.machine.halt_eq] at h
  exact h

theorem builds {ε : Bool} {ok : Oracle.Answer → Prop} (w : Computes a b f) :
    Oracle.Builds ε ok a.encode (fun x => b.encode (f x)) := by
  refine Oracle.TM.builds w.machine.program w.machine.main w.machine.initial ε w.machine.input
    w.machine.output w.time (executes w) ?_
  exact (Oracle.TM.polynomial (fun x => (a.encode x).length)
    w.outputBound.bound).smaller w.outputBound.length_le

end Holant.Compatibility

#print axioms Holant.Compatibility.builds
