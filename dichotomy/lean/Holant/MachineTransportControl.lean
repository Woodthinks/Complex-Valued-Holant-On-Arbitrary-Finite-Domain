import Holant.MachineTransportIntrinsic
import Holant.MachinePiecesMap
import Holant.MachineExchange
import Holant.ChannelFlagScanSwap

/-!
# Matched cuts in rectangular and physical coordinates

The calculated projection is the weighted two-copy exchange in the
certifying frame, conjugated independently on the two wires. The
matrix-unit proof identifies the unweighted output with the exchange
used by the structural recursion.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Transport
open Channel Matrix Oracle.Chart
open scoped Kronecker

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (M : Blocks X Y)

theorem pieces : Pieces M.shared M.b := by
  refine ⟨Filtration.ReplayOp.exchange_unit M,
    fun _ _ ne => Filtration.ReplayOp.shared_cross M ne,?_,?_⟩
  · intro i a b
    by_cases e : a = b
    · subst b
      simp [Blocks.shared,Matrix.trace_sum,Channel.Frame.unit_trace,Blocks.B]
    · simp [Blocks.shared,Matrix.trace_sum,Channel.Frame.unit_trace,e]
  · intro i
    let _ := amplitude_nonempty (M.beta i)
    have hb : 0 < M.b i := by simpa [Blocks.B] using Fintype.card_pos (α := M.B i)
    exact_mod_cast hb.ne'

theorem copy_gate : Pieces.equal M.shared =
    Register.control (MatchedSpace.block M) (MatchedSpace.block M) := by
  simp only [Pieces.equal,Pieces.block,Register.control,MatchedSpace.block_shared]

theorem swap_gate : Pieces.swap M.shared = Center.exchangeGate M := rfl

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  {U V : Op X} {S T : Op Y} {A B : Op Z}
  {F : Matrix (X × Y) Z ℂ}

theorem physical (h : M.rho = F * Fᴴ) (uv : U * V = 1) (vu : V * U = 1)
    (st : S * T = 1) (ts : T * S = 1) (ab : A * B = 1) (D : Op X) :
    D ∈ Space (Pieces.entries (Pieces.relocate M.shared U V)) ↔
      D * (U * support M * V) = D ∧ Pushed ((U ⊗ₖ S) * F * A) D := by
  rw [Pieces.move_space uv vu]
  change V * D * U ∈ space M ↔ _
  rw [arbitrary h uv vu st ts ab]
  have g : U * (V * D * U) * V = D := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,uv,Matrix.one_mul,Matrix.mul_assoc,uv,Matrix.mul_one]
  rw [g]

omit [DecidableEq Y] in
theorem exchanged (vu : V * U = 1)
    {d : ℕ} (hd : ∀ i, M.b i ≤ d) (hs : Multiplicity.Distinct ℂ d) :
    let Q := Pieces.normalized (Pieces.relocate M.shared U V) M.b
    Multiplicity.recover d Q = (U ⊗ₖ U) * Center.exchangeGate M * (V ⊗ₖ V) ∧
    Multiplicity.recover d Q * Multiplicity.recover d Q =
      (U ⊗ₖ U) * Register.control (MatchedSpace.block M) (MatchedSpace.block M) * (V ⊗ₖ V) := by
  have g := (pieces M).move vu
  dsimp only
  rw [g.recovered hs hd,g.swapped,Pieces.move_swap,Pieces.move_equal,
    swap_gate,copy_gate]
  exact ⟨rfl,rfl⟩

end Holant.Pauli.Transport
