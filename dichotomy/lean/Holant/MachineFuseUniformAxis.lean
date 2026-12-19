import Holant.MachineFuseExpectation
import Holant.MachineFuseSite
import Holant.ChannelFlagUniform

/-!
# Moments on a subsystem of free positions

Products of the virtual axis matrices are read from their represented
actions. The other positions, including every detached pure pair,
have already been traced out in the retained density.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Change Channel.Filtration.Controlled
open scoped Kronecker

variable {X I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {s : Finset I} (V : Matrix X (Config T) ℂ)

theorem axis_acts (j : s) (M : Op (T j)) :
    action (jointView V s) (Axes.axis (X := fun i : s => T i) j M) =
      action (chart V j.val) M := by
  let L := Axes.slot (X := T) j.val M
  have hv : L j.val = M := Function.update_self _ _ _
  have hs : select L s = select L {j.val} := by
    funext i
    by_cases hi : i = j.val
    · subst i
      simp [select,j.property]
    simp [select,L,Axes.slot,hi]
  have ht : Axes.axis (X := fun i : s => T i) j M =
      kron (X := fun i : s => T i) (Y := fun i : s => T i) (fun i => L i.val) := by
    have eq : Axes.slot (X := fun i : s => T i) j M = (fun i : s => L i.val) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [L,Axes.slot]
      simp [L,Axes.slot,hi]
    rw [Axes.axis,eq]
    rfl
  rw [ht,all_action V s L,hs,← one_action V L,hv]

variable [Fintype X] {V} (hv : Vᴴ * V = 1) (f : Config T → ℂ)

include hv in
theorem moment_one (j : s) (M : Op (T j)) :
    trace (reduced f (Bundle.view T s) * Axes.axis (X := fun i : s => T i) j M) =
      trace (reduced f (Bundle.one T j.val) * M) := by
  rw [← seen s f hv,axis_acts]
  exact expectation f hv (Bundle.one T j.val) M

include hv in
theorem moment_two {i j : s} (hne : i ≠ j) (M : Op (T i)) (N : Op (T j)) :
    trace (reduced f (Bundle.view T s) *
      (Axes.axis (X := fun i : s => T i) i M * Axes.axis (X := fun i : s => T i) j N)) =
      trace (reduced f ((Bundle.one T j.val).add i.val (by simp [mt Subtype.ext hne])) * (M ⊗ₖ N)) := by
  rw [← seen s f hv,← action_mul (jointView_iso V s hv),axis_acts,axis_acts,
    ← Matrix.mul_assoc,← Matrix.trace_mul_comm]
  exact two_seen (mt Subtype.ext hne) f hv M N

end Holant.Pauli.Slot.Hilbert
