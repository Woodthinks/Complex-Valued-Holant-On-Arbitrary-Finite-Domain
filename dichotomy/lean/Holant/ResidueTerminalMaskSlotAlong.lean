import Holant.ResidueTerminalPhysicalHeadFits
import Holant.MachineRegisteredSupportRead
import Holant.ClassicalRouteIntegralSlice

/-! The mask slot's two rectangular matrices have explicit common
place representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Descent Channel.Filtration.Controlled Oracle.Chart.JointFrame
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Field K] {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (ν : Place K)

omit [DecidableEq D] in
/-- A spectator word injects into the physical alphabet once the
selected letter is fixed. -/
theorem rest_card_le_alphabet (e : JointFrame.Word A ↪ D) (i : I) :
    Fintype.card (Rest A i) ≤ Fintype.card D := by
  let a : A i := Classical.arbitrary _
  let send (w : Rest A i) : D := e ((Equiv.piSplitAt i A).symm (a,w))
  apply Fintype.card_le_of_injective send
  intro x y same
  have eq := e.injective same
  have read := congrArg (Equiv.piSplitAt i A) eq
  simpa [send] using congrArg Prod.snd read

omit [DecidableEq D] in
theorem rest_unit_of_embedding {p : ℕ} [CharP K p] (e : JointFrame.Word A ↪ D) (i : I)
    (large : Fintype.card D < p) : (Fintype.card (Rest A i) : K) ≠ 0 := by
  intro zero
  have positive : 0 < Fintype.card (Rest A i) := Fintype.card_pos
  have divides := (CharP.cast_eq_zero_iff K p _).mp zero
  have bound := rest_card_le_alphabet (A := A) e i
  have le := Nat.le_of_dvd positive divides
  omega

omit [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] in
theorem canonical_slotEmbedding (i : I) :
    Along ν (slotEmbedding (A := A) (K := ℂ) i) (slotEmbedding (A := A) (K := K) i) := by
  let U : Matrix (JointFrame.Word A × JointFrame.Word A) (A i × A i) ν.A :=
    (binaryEmbedding ν.A).submatrix ((Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i A)) id
  refine ⟨U,?_,?_⟩ <;> ext x y <;> simp [slotEmbedding,U,binaryEmbedding,apply_ite]

omit [∀ (i : I), Nonempty (A i)] in
theorem canonical_slotReadback (i : I) (unit : (Fintype.card (Rest A i) : K) ≠ 0) :
    Along ν (slotReadback (A := A) (K := ℂ) i) (slotReadback (A := A) (K := K) i) := by
  have factor := (Scalar.nat ν (Fintype.card (Rest A i))).inv unit
  simpa [slotReadback] using (canonical_slotEmbedding (A := A) ν i).transpose.smul factor

omit [Fintype D] [∀ (i : I), Nonempty (A i)] in
/-- Both frames use the same mask inclusion and the same spectator
dimension; no complex square root is involved. -/
theorem mask_slot_frame (e : JointFrame.Word A ↪ D) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) :
    Along ν (JointFrame.stack (inc ℂ e) (inc ℂ e)ᵀ * slotEmbedding (A := A) (K := ℂ) i)
      (JointFrame.stack (inc K e) (inc K e)ᵀ * slotEmbedding (A := A) (K := K) i) ∧
    Along ν (slotReadback (A := A) (K := ℂ) i * JointFrame.stack (inc ℂ e)ᵀ (inc ℂ e))
      (slotReadback (A := A) (K := K) i * JointFrame.stack (inc K e)ᵀ (inc K e)) := by
  have u := coordinate_inclusion ν e
  have v := coordinate_restriction ν e
  exact ⟨(u.stack v).mul (canonical_slotEmbedding ν i),
    (canonical_slotReadback ν i unit).mul (v.stack u)⟩

omit [Fintype D] [∀ (i : I), Nonempty (A i)] in
/-- The same integral native units adjust both rectangular matrices in
reciprocal directions. -/
theorem mask_slot_native_unit (e : JointFrame.Word A ↪ D) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) (h : A i → ν.Aˣ) :
    let H := Matrix.diagonal (fun x => ν.A.subtype (h x).val)
    let H' := Matrix.diagonal (fun x => ν.A.subtype ((h x)⁻¹).val)
    let R := Matrix.diagonal (fun x => ν.reduce (h x).val)
    let R' := Matrix.diagonal (fun x => ν.reduce ((h x)⁻¹).val)
    Along ν ((JointFrame.stack (inc ℂ e) (inc ℂ e)ᵀ * slotEmbedding (A := A) (K := ℂ) i) * JointFrame.stack H' H)
      ((JointFrame.stack (inc K e) (inc K e)ᵀ * slotEmbedding (A := A) (K := K) i) * JointFrame.stack R' R) ∧
    Along ν (JointFrame.stack H H' * (slotReadback (A := A) (K := ℂ) i * JointFrame.stack (inc ℂ e)ᵀ (inc ℂ e)))
      (JointFrame.stack R R' * (slotReadback (A := A) (K := K) i * JointFrame.stack (inc K e)ᵀ (inc K e))) := by
  obtain ⟨left,right⟩ := mask_slot_frame (A := A) ν e i unit
  have hdiag := unit_diagonal ν h
  have back := unit_diagonal_inverse ν h
  exact ⟨left.mul (back.stack hdiag), (hdiag.stack back).mul right⟩

end Holant.Oracle.Chart.Transfer.Along
