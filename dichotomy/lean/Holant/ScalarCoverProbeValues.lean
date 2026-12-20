import Holant.ScalarCoverProbeRay
import Holant.MachineTerminalSectorEntries

/-! A projective comparison can be performed on two indexed rows by
testing their non-vanishing and all their two by two minors. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {X : Type} {A K : X → Type} [∀ x,Field (K x)]
  {enc : X → Oracle.Word} {e : Index K} {B : ∀ x,Book (A x)}

def ProbeValues (enc : X → Oracle.Word) (e : Index K) (B : ∀ x,Book (A x))
    (v : ∀ x,A x → K x) : Prop :=
  ∀ {Y : Type} {code : Y → Oracle.Word} (r : Y → X) (t : ∀ y,A (r y)),
    Computes code (fun y => enc (r y)) → Book.Read code (fun y => B (r y)) t →
      (e.pull r).Val code (fun y => v (r y) (t y))

variable (ops : e.RingOps false (fun _ => True) enc)
  (list : Book.Listable enc B) {u v : ∀ x,A x → K x}
include ops list

theorem probeValues_live (read : ProbeValues enc e B u) :
    Tests enc (fun x => u x ≠ 0) := by
  have live : Tests enc (fun x => ∃ i,u x i ≠ 0) := by
    apply Book.any list
    intro Y code r i hr hi
    exact ((read r i hr hi).eq (ops.read r hr).zero).not
  exact live.iff fun _ => Function.ne_iff.symm

theorem probeValues_compare (a : ProbeValues enc e B u) (b : ProbeValues enc e B v) :
    Tests enc (fun x => ProbeRay (u x) (v x)) := by
  have eq : Tests enc (fun x => ∀ i j,u x i * v x j = v x i * u x j) := by
    apply Book.all list
    intro Y code r i hr hi
    apply Book.all (list.read r hr)
    intro Z word s j hs hj
    have know := hr.read s hs
    have val := hi.read s hs
    let src := r ∘ s
    have op := ops.read src know
    exact (op.mul (a src (fun z => i (s z)) know val) (b src j know hj)).eq
      (op.mul (b src (fun z => i (s z)) know val) (a src j know hj))
  exact ((probeValues_live ops list a).and ((probeValues_live ops list b).and eq)).iff
    fun _ => ProbeRay.check.symm

end Holant.Oracle.Chart.Weyl
