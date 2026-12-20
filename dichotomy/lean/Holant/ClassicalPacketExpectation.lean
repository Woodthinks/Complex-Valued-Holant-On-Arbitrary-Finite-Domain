import Holant.ClassicalPacketAction
import Holant.ClassicalPacketLocalTest

/-! Read a local packet expectation in the tensor chart for its
selected sector. This formula does not require the sector to be live. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Change Pauli.Slot Pauli.Slot.Array
open scoped Classical

variable {D W E : Type} {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  [Fintype D] (pin : (Σ v,I v) ≃ E × Bool) (f : ∀ v,(I v → D) → ℂ)
  (M : E → Channel.Op D) (v : W)

def packetOperator : Channel.Op (I v → D) :=
  kron fun i => faceAction (pin ⟨v,i⟩).2 (M (pin ⟨v,i⟩).1)

theorem packetExpectation_eq :
    packetExpectation pin f M v = star (f v) ⬝ᵥ (packetOperator pin M v *ᵥ f v) := by
  unfold packetExpectation packetOperator
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_assoc,mul_comm (f v y)]
  refine congrArg (star (f v x) * ·) (congrArg (· * f v y) (Finset.prod_congr rfl ?_))
  intro i _
  change _ = faceAction (pin ⟨v,i⟩).2 (M (pin ⟨v,i⟩).1) (x i) (y i)
  cases (pin ⟨v,i⟩).2 <;> rfl

variable {J : I v → Type} {R : ∀ i,J i → Channel.Op D} (L : ∀ i,Grid (R i)) (a : Config J)

theorem packetOperator_chart (T : ∀ i,Channel.Op (Row L a i))
    (port : ∀ i,faceAction (pin ⟨v,i⟩).2 (M (pin ⟨v,i⟩).1) =
      Channel.expand ((L i).V (a i)) (kron (X := (L i).T (a i)) (Y := (L i).T (a i))
        (fun j => T ⟨i,j⟩))) :
    packetOperator pin M v = Channel.expand (Array.chart L a) (kron T) := by
  rw [Array.expand_kron]
  exact congrArg kron (funext port)

theorem packetExpectation_chart (T : ∀ i,Channel.Op (Row L a i))
    (action : packetOperator pin M v = Channel.expand (Array.chart L a) (kron T)) :
    let u := localKet L (f v) a
    packetExpectation pin f M v = star u ⬝ᵥ (kron T *ᵥ u) := by
  rw [packetExpectation_eq,action]
  dsimp only [localKet]
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rfl

theorem packetExpectation_sector
    (port : ∀ i,faceAction (pin ⟨v,i⟩).2 (M (pin ⟨v,i⟩).1) = R i (a i)) :
    let u := localKet L (f v) a
    packetExpectation pin f M v = star u ⬝ᵥ u := by
  have eq : packetOperator pin M v = Array.chart L a * (Array.chart L a)ᴴ :=
    (congrArg kron (funext port)).trans ((grid L).supp a).symm
  rw [packetExpectation_eq,eq]
  dsimp only [localKet]
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

end Holant.Many.Local
