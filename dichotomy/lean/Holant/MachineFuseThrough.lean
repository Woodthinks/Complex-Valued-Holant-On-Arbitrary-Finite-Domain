import Holant.MachineFusePropagation
import Holant.MachineFusePair

/-!
# Propagation of a recovered projective basis along a pure pair

The flatness test at the incoming position gives the normalizing
scalar. The outgoing register is read on the product of the original
history and the history of the chosen local ket.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Slot
open scoped Kronecker ComplexOrder
variable {C D X I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {h k : History S} {P : Placement C D X}
  [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
  {f : Change.Config A → ℂ} {i j : I}
  (H : Physical S) {V : Matrix X (Change.Config A) ℂ}
  (hv : Vᴴ * V = 1) (hr : Change.Ready f)
  (hf : k.Has P (Channel.expand V (vecMulVec f (star f))))

include H hv hr hf in
theorem on_position (hg : h.Registered P (Slot.chart V i)) :
    Change.reduced f (Change.Bundle.one A i) = (Fintype.card (A i) : ℂ)⁻¹ • (1 : Op (A i)) := by
  obtain ⟨n,g,T,_,ht⟩ := hg
  have hs := (copied_iff _ _).mp ht
  exact flat H T (chart_iso hv i) hs hf (hr.full i) (Change.reduced_trace f _ hr.normalized)
    (Hilbert.expectation f hv (Change.Bundle.one A i))

include H hv hr hf in
theorem over_pair (Q : Change.Paired f i j)
    (he : k.Has (P.pair P) (Channel.expand (Slot.chart V j ⊗ₖ Slot.chart V j)
      (flipGate (swapLeft (A j) (rest A j)))))
    (hg : h.Registered P (Slot.chart V i)) :
    (h.join k).Registered P (Slot.chart V j) := by
  obtain ⟨c,hc,hu,hw⟩ := Q.normalize (on_position H hv hr hf hg)
  obtain ⟨n,g,T,size,ht⟩ := hg
  refine ⟨n,g,T.partner hu hw,size.trans (congrArg (· ^ 2) (Fintype.card_congr Q.align)),?_⟩
  apply (copied_iff _ _).mpr
  exact ((copied_iff _ _).mp ht).propagate H hf he
    (div_ne_zero Q.positive.ne' (mul_ne_zero (star_ne_zero.mpr hc) hc))
    (fun b => Q.transfer hv hc (T.U b))

end Holant.Pauli.History
