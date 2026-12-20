import Holant.MachineRouteLiveProjector
import Holant.MachineTerminalProjectorPhysical

/-! Every live terminal matrix sector has nonzero trace in the same
residue field, so a product visit has an invertible normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Channel.Filtration Pauli Pauli.Slot Pauli.Slot.Hilbert Descent
open scoped Classical

variable {D K Ω : Type} [Fintype D] [DecidableEq D] [Field K] [Field Ω]
  {p : ℕ} [CharP Ω p] {π : Place Ω} {ρ : K →+* Ω}
  {a : ChartFrame D D Ω}

theorem HoldsMatrixSector.trace_nonzero
    {J : Type} [Fintype J] {E : J → Channel.Op D} (G : Slot.Grid E)
    (i : G.I) (j : J) {R : Matrix (D × D) (D × D) K}
    (h : a.HoldsMatrixSector π ρ (G.matrixSector i j) R)
    (large : Fintype.card D ^ 2 < p) : R.trace ≠ 0 := by
  obtain ⟨B,along,eq⟩ := h
  let T := G.position i j
  let n := Fintype.card (G.T j i × G.T j i)
  have tr : (G.matrixSector i j).trace = (n : ℂ) := by
    change (space T).trace = _
    rw [space,Matrix.trace_mul_comm,iso (G.position_iso i j),Matrix.trace_one]
  have tr' : (Controlled.conj (a.source.pair a.source.dual).g (G.matrixSector i j)).trace = (n : ℂ) := by
    rw [ReplayOp.View.trace,tr]
  have bound : n ≤ Fintype.card D ^ 2 := by
    have u := Matrix.rank_mul_le_right (Tᴴ) T
    rw [G.position_iso i j,Matrix.rank_one] at u
    have size := u.trans (Matrix.rank_le_card_height T)
    rw [Fintype.card_prod] at size
    rw [show n = Fintype.card (G.T j i × G.T j i) from rfl,Fintype.card_prod,pow_two]
    have positive : 0 < Fintype.card (Slot.rest (G.T j) i) := Fintype.card_pos
    have card : Fintype.card (G.T j i) ≤ Fintype.card D :=
      (Nat.le_mul_of_pos_right _ positive).trans size
    exact Nat.mul_le_mul card card
  have mapped := along.trace_pair
  rw [tr'] at mapped
  have numeric := mapped.number
  have traces : ρ R.trace = B.trace := by
    calc
      ρ R.trace = (R.map ρ).trace := (trace_map_exchange ρ R).symm
      _ = ((a.numeric.pair a.numeric.dual).push B).trace := congrArg Matrix.trace eq
      _ = B.trace := push_trace (a.numeric.pair a.numeric.dual) B
  intro zero
  rw [zero,map_zero] at traces
  rw [← traces] at numeric
  exact (bound.trans_lt large).not_ge (Nat.le_of_dvd Fintype.card_pos
    ((CharP.cast_eq_zero_iff Ω p n).mp numeric.symm))

end Holant.Oracle.Chart.Transfer
