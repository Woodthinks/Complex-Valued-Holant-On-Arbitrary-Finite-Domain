import Holant.MachineTerminalRankComparisons
import Holant.ClassicalRouteChartFrame
import Holant.ResidueTerminalSourceSlot

/-! The rank of a computed terminal matrix sector is the rank of its
physical complex sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Channel.Filtration Channel.Filtration.ReplayOp Descent Pauli
open scoped Classical

variable {D K Ω : Type} [Fintype D] [DecidableEq D] [Field K] [Field Ω]
  {p : ℕ} [CharP Ω p] {ν : Place Ω} {ρ : K →+* Ω} {a : ChartFrame D D Ω}

theorem BasisMap.Holds.rank_eq {M : Channel.Op D} {N : Matrix D D K}
    {f : BasisMap D D Ω} (h : f.Holds ν ρ M N) (idem : M * M = M)
    (large : Fintype.card D < p) : N.rank = M.rank := by
  have numericIdem : N * N = N := (idem ▸ h.mul h).unique h
  have fieldRank := idempotent_rank_field_map ρ N numericIdem large
  obtain ⟨B,along,eq⟩ := h
  calc
    N.rank = (N.map ρ).rank := fieldRank.symm
    _ = (f.push B).rank := by rw [eq]
    _ = B.rank := f.push_rank B
    _ = M.rank := along.rank_eq idem large

theorem HoldsMatrixSector.rank_eq {Q : Channel.Op (D × D)}
    {R : Matrix (D × D) (D × D) K} (h : a.HoldsMatrixSector ν ρ Q R)
    (idem : Q * Q = Q) (large : Fintype.card (D × D) < p) : R.rank = Q.rank := by
  have numericIdem : R * R = R := (idem ▸ h.mul h).unique h
  have fieldRank := idempotent_rank_field_map ρ R numericIdem large
  obtain ⟨B,along,eq⟩ := h
  let u := (a.source.pair a.source.dual).g
  have sourceIdem : Controlled.conj u Q * Controlled.conj u Q = Controlled.conj u Q := by
    rw [← Controlled.conj_mul,idem]
  have placedRank := along.rank_eq sourceIdem large
  have sourceRank : (Controlled.conj u Q).rank = Q.rank :=
    rank_paired_conjugate Q u.val u.inv u.val_inv u.inv_val
  calc
    R.rank = (R.map ρ).rank := fieldRank.symm
    _ = ((a.numeric.pair a.numeric.dual).push B).rank := by rw [eq]
    _ = B.rank := (a.numeric.pair a.numeric.dual).push_rank B
    _ = (Controlled.conj u Q).rank := placedRank
    _ = Q.rank := sourceRank

theorem HoldsMatrixSector.slot_rank {J : Type} [Fintype J] {E : J → Channel.Op D}
    (grid : Slot.Grid E) (i : grid.I) (j : J)
    {R : Matrix (D × D) (D × D) K}
    (h : a.HoldsMatrixSector ν ρ (grid.matrixSector i j) R)
    (large : Fintype.card (D × D) < p) :
    R.rank = Fintype.card (grid.T j i) ^ 2 := by
  have idem : grid.matrixSector i j * grid.matrixSector i j = grid.matrixSector i j := by
    change Slot.Hilbert.space (grid.position i j) * Slot.Hilbert.space (grid.position i j) = _
    exact Slot.Hilbert.projection (grid.position_iso i j)
  rw [HoldsMatrixSector.rank_eq h idem large]
  exact Slot.Hilbert.space_rank (grid.position i j) (grid.position_iso i j)

end Holant.Oracle.Chart.Transfer
