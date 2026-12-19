import Holant.ChannelFlagScanPair
import Holant.ChannelFlagPhysicalSplit

/-!
# Recovering a position algebra by a two-copy exchange

Only the exchange of this position inside its own block is required.
Taking a partial trace against an arbitrary test matrix gives the exact
trace-adjoint projection used in the splitting theorem.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Controlled.Axes Link
open scoped Classical Kronecker

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]
    (e : Word X ↪ D) (i : I) {G : View K D}

def gate (K : Type) [Field K] : Op K (D × D) :=
  ∑ a : X i, ∑ b : X i, extend e (axis i (Matrix.single a b 1)) ⊗ₖ
    extend e (axis i (Matrix.single b a 1))

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [DecidableEq D] in
theorem trR_sum {J : Type} (s : Finset J) (M : J → Op K (D × D)) :
    trR (∑ a ∈ s, M a) = ∑ a ∈ s, trR (M a) := by
  ext x y
  simp only [trR,Matrix.of_apply,Matrix.sum_apply]
  exact sum_comm

theorem gate_apply (M : Op K D) :
    trR (gate e i K * (1 ⊗ₖ M)) = extend e (axis i (read e i M)) := by
  rw [gate,axis_sum i (read e i M)]
  simp only [Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,trR_sum,trR_product,
    Axes.read,Matrix.of_apply,extend,Matrix.mul_sum,Matrix.mul_smul,Matrix.smul_mul]

theorem gate_carries (h : Stable (G.pair G) (gate e i K)) :
    Carries G G (fun M => extend e (axis i (read e i M))) := by
  intro r M hm
  dsimp only
  rw [← gate_apply]
  apply trace_layer (H := G)
  apply h.left
  have u : 1 ∈ layer G 0 := unit _
  simpa only [zero_add] using pair_layer u hm


end ReplayOp
end Holant.Channel.Filtration