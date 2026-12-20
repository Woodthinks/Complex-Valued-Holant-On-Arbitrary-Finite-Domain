import Holant.MachineScanSignal
import Holant.ClassicalLiftBlock
import Holant.MachineTerminalFramedGrid

/-! A terminal matrix-space projector has a nonzero reduction whenever
the characteristic exceeds the dimension of its underlying space. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Channel.Filtration Pauli Pauli.Slot Pauli.Slot.Hilbert Descent
open scoped Classical

variable {D K Ω : Type} [Fintype D] [DecidableEq D] [Field K] [Field Ω]
  {p : ℕ} [CharP Ω p] {π : Place Ω} {ρ : K →+* Ω}
  {a : ChartFrame D D Ω}

theorem Along.nonzero_of_trace_nat {X : Type} [Fintype X]
    {A : Matrix X X ℂ} {B : Matrix X X Ω} (h : Along π A B)
    {n : ℕ} (positive : 0 < n) (large : n < p) (traceA : A.trace = n) :
    B ≠ 0 := by
  intro zero
  have mapped := h.trace_pair
  rw [traceA] at mapped
  have eq := mapped.number
  rw [zero,Matrix.trace_zero] at eq
  exact large.not_ge (Nat.le_of_dvd positive
    ((CharP.cast_eq_zero_iff Ω p n).mp eq.symm))

theorem HoldsMatrixSector.nonzero
    {J : Type} [Fintype J] {E : J → Channel.Op D} (G : Slot.Grid E)
    (i : G.I) (j : J) {R : Matrix (D × D) (D × D) K}
    (h : a.HoldsMatrixSector π ρ (G.matrixSector i j) R)
    (large : Fintype.card D ^ 2 < p) : R ≠ 0 := by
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
  have live : B ≠ 0 := along.nonzero_of_trace_nat Fintype.card_pos (bound.trans_lt large) tr'
  intro zero
  rw [zero,Matrix.map_zero _ (map_zero ρ)] at eq
  apply live
  apply (a.numeric.pair a.numeric.dual).push_injective
  rw [← eq,BasisMap.push_zero]

end Holant.Oracle.Chart.Transfer
