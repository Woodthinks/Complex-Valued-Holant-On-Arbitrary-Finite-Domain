import Holant.MachineTerminalRenamedSlotGauge

/-! A product frame change on the actual letters, including its
induced action on both directions of the matrix slots. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer
open scoped Classical

def ProductFrameRelation {J D K : Type} [Fintype D] [Fintype J] [DecidableEq J] [Field K]
    (B : J → Type) [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
    (a₀ : Matrix D (Word B) K) (b₀ : Matrix (Word B) D K)
    (a₁ : Matrix D (Word B) K) (b₁ : Matrix (Word B) D K) : Prop :=
    ∃ (z : K) (R F : ∀ i,Matrix (B i) (B i) K),
      z ≠ 0 ∧ (∀ i,R i * F i = 1) ∧ (∀ i,F i * R i = 1) ∧
      b₁ * a₀ = z • kron R ∧ b₀ * a₁ = z⁻¹ • kron F ∧
      ∀ i, stack a₁ b₁ * slotEmbedding (A := B) (K := K) i =
          (stack a₀ b₀ * slotEmbedding (A := B) (K := K) i) * stack (F i) (R i) ∧
        slotReadback (A := B) (K := K) i * stack b₁ a₁ =
          stack (R i) (F i) * (slotReadback (A := B) (K := K) i * stack b₀ a₀)

end Holant.Oracle.Chart.JointFrame
