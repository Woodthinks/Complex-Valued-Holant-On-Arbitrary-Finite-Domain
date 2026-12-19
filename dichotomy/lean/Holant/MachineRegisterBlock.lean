import Holant.MachineRegisterScalar
import Holant.MachineRegisterLines
import Holant.MachineBlocks

/-!
# The block interface for the physical and line sweeps
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Oracle ClassicalSum ClassicalSum.Cycle

variable {L k : Type} [Field k] {d b : ℕ} (R : Register k)

def block (N : R.Naming L d b) (v : k) (hv : v ≠ 0) (ws : List (Walk k)) :
    Block L k d b where
  reference := v * R.reference
  live := mul_ne_zero hv R.reference_live
  registered := R.assemble N
  cycles := ws

theorem block_scalar (N : R.Naming L d b) (v : k) (hv : v ≠ 0) (ws : List (Walk k)) :
    Block.contraction (some (R.block N v hv ws)) =
      v * R.value * (ws.map Walk.contraction).prod := by
  simp only [Block.contraction,block,mul_assoc]
  rw [← mul_assoc R.reference, R.scalar N]

namespace Program
variable {X : Type} {enc : X → Word} {K J : X → Type} [∀ x, Field (K x)] {e : Index K}
  {S : ∀ x, Register (K x)} {w : ℕ}
  {a : ∀ x, (S x).Enumeration} {c : ∀ x, (S x).Lettering}
  {v : ∀ x, K x} {ws : ∀ x, List (Walk (K x))}
  {name : ∀ x, J x → Word}
  (h : Program enc e S a c d w) (N : ∀ x, (S x).Naming (J x) d b)
  (ops : e.RingOps false (fun _ => True) enc)

include h ops in
theorem blockData (hv : ∀ x, v x ≠ 0)
    (reference : e.Item false (fun _ => True) enc v)
    (cycles : Walks enc e ws)
    (labels : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (l : ∀ y, J (t y)),
      Computes code (fun y => enc (t y)) → Tape code (fun y => name (t y)) l →
      Decode code (e.pull t) (fun y => S (t y)) (fun y => c (t y)) (fun y => N (t y)) l) :
    BlockData enc name e (fun x => (S x).block (N x) (v x) (hv x) (ws x)) where
  reference := ops.mul reference (h.reference ops)
  cycles := cycles
  frame := ⟨c,h.rendered N ops⟩
  lines t l ht hl :=
    (h.read t ht).lines (fun y => N (t y)) (ops.read _ ht) (labels t l ht hl)

end Program
end Holant.Quadratic.Mixed.WeylNetwork.Register
