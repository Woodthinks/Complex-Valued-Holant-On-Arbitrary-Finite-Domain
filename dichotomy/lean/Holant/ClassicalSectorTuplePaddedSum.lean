import Holant.ClassicalSectorTupleJointAverage

/-! Compare a canonically padded block with the freely averaged tuple
table used by the sweep. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open ClassicalSum
open scoped Classical

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
  {L : I → K → Type} [∀ i k,Fintype (L i k)] (tag : I → K)
  {F : Type} [Field F] [DecidableEq F] {d b : ℕ}

theorem joint_average_detects_padded_block
    (full : Option (Block (Full (L := L)) F d b))
    (compact : Option (Block (Compact (L := L) tag) F d b))
    (pad : Compact (L := L) tag ↪ Full (L := L))
    (on : ∀ z,Block.lines full (pad z) = Block.lines compact z)
    (off : ∀ z,z ∉ Set.range pad → Block.lines full z = 0)
    (unit : (Fintype.card (Spectator (L := L) tag) : F) ≠ 0) :
    (∑ row : Full (L := L),
      (Fintype.card (Spectator (L := L) tag) : F)⁻¹ *
        Block.lines compact (select tag row)) ≠ 0 ↔
      (∑ row,Block.lines full row) ≠ 0 := by
  have same : (∑ row,Block.lines compact row) = ∑ row,Block.lines full row := by
    exact Fintype.sum_of_injective pad pad.injective _ _ off (fun z => (on z).symm)
  rw [sum_joint_average tag (Block.lines compact) unit,same]

end Holant.Pauli.Display.SectorTuple
