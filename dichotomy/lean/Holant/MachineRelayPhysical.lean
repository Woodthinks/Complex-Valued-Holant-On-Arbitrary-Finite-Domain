import Holant.MachineRelayUnit

/-!
# Forced transition on the recovered line projectors

The arbitrary incoming and outgoing registers may have been obtained
at unrelated histories. The mixed overlap table identifies the
transported register with the prescribed outgoing one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Slot Oracle.Chart
open scoped Kronecker ComplexOrder

variable {C D X I J K : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {h k w : History S} {P : Placement C D X}
  [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
  {f : Change.Config A → ℂ} {i j : I}
  (H : Physical S) {V : Matrix X (Change.Config A) ℂ}
  (hv : Vᴴ * V = 1) (hr : Change.Ready f)
  (hf : k.Has P (Channel.expand V (vecMulVec f (star f))))
  [Fintype J] [AddCommGroup J] [Fintype K] [AddCommGroup K]
  (T : Projective (A i) J) (L : Projective (A j) K)

include H hv hr hf in
theorem transition (Q : Change.Paired f i j)
    (he : k.Has (P.pair P) (Channel.expand (Slot.chart V j ⊗ₖ Slot.chart V j)
      (flipGate (swapLeft (A j) (rest A j)))))
    (hg : h.Copies P (fun a => action (Slot.chart V i) (T.U a)))
    (hd : w.Copies P (fun a => action (Slot.chart V j) (L.U a))) :
    ∃ Z : Matrix (A j) (A i) ℂ, Q.W * Z = 1 ∧ Z * Q.W = 1 ∧
      ∃ e : K ≃ J, ∀ t, L.lineProjector t = Relay.pass Q.W Z (T.lineProjector (e t)) := by
  have hflat := flat H T (chart_iso hv i) hg hf (hr.full i) (Change.reduced_trace f _ hr.normalized)
    (Hilbert.expectation f hv (Change.Bundle.one A i))
  obtain ⟨c,hc,hu,hw⟩ := Q.normalize hflat
  let B := T.partner hu hw
  have hm : (h.join k).Copies P (fun a => action (Slot.chart V j) (B.U a)) :=
    hg.propagate H hf he (div_ne_zero Q.positive.ne' (mul_ne_zero (star_ne_zero.mpr hc) hc))
      (fun a => Q.transfer hv hc (T.U a))
  obtain ⟨e,ht⟩ := compatible H B L (chart_iso hv j) hm hd
  refine ⟨(star c * c) • Q.Wᴴ,?_,?_,e,?_⟩
  · rw [Matrix.mul_smul,mul_comm (star c)]
    rwa [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hu
  · rw [Matrix.smul_mul]
    rwa [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hw
  intro t
  obtain ⟨_,_,h⟩ := ht t
  exact (B.line_of_multiple L h).trans (T.jump hc hu hw _)

end Holant.Pauli.History
