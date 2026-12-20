import Holant.MachineScanPlace
import Holant.ResidueIdempotent
import Holant.MachineTerminalFrames
import Holant.ResiduePieceBounds
import Holant.MachineJointMatrixUnits

/-! The common valuation ring preserves the rank of an idempotent
whenever both ranks are below the residue characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Descent

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]
  {p : ℕ} [CharP K p] {v : Place K}
  {P : Matrix D D ℂ} {Q : Matrix D D K}

theorem rank_eq (h : Along v P Q) (idempotent : P * P = P)
    (large : Fintype.card D < p) : Q.rank = P.rank := by
  obtain ⟨A,hA,hQ⟩ := h
  have idem : A.map v.A.subtype * A.map v.A.subtype = A.map v.A.subtype := by
    rw [hA]
    exact idempotent
  simpa only [hA,hQ] using
    (Oracle.Chart.idempotent_rank_specializes large v.A.subtype v.reduce
      v.A.subtype_injective A idem)

end Holant.Oracle.Chart.Transfer.Along

namespace Holant.Oracle.Chart
open Matrix
open scoped Classical

variable {K D A B : Type} [Field K] [Fintype D] [Fintype A] [Fintype B]
  [DecidableEq D] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- An idempotent keeps its rank under a field embedding when the
characteristic exceeds the matrix dimension. -/
theorem idempotent_rank_field_map {L : Type} [Field L] {p : ℕ} [CharP L p]
    (φ : K →+* L) (M : Matrix D D K) (square : M * M = M)
    (large : Fintype.card D < p) : (M.map φ).rank = M.rank := by
  have sq : M.map φ * M.map φ = M.map φ := by rw [← Matrix.map_mul,square]
  have traces : (((M.map φ).rank : ℕ) : L) = (M.rank : L) := by
    rw [← idempotent_trace _ sq,← AddMonoidHom.map_trace φ,idempotent_trace M square,map_natCast]
  have h := (CharP.cast_eq_iff_mod_eq L p).mp traces
  rwa [Nat.mod_eq_of_lt ((Matrix.rank_le_card_width (M.map φ)).trans_lt large),
    Nat.mod_eq_of_lt ((Matrix.rank_le_card_width M).trans_lt large)] at h

omit [Fintype D] [Fintype A] [Fintype B] [DecidableEq D] [DecidableEq A] [DecidableEq B] in
/-- A two-sided compression preserves rank when the original
operator is recovered by the paired expansion. -/
theorem corner_rank {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix X X K) (R : Matrix Y Y K)
    (U : Matrix X Y K) (V : Matrix Y X K)
    (compress : V * Q * U = R) (expand : U * R * V = Q) : Q.rank = R.rank := by
  apply le_antisymm
  · rw [← expand]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← compress]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [DecidableEq D] in
/-- If the product of the slot dimensions already fills the active
sector, a paired matrix-unit frame has a one-dimensional spectator. -/
theorem full_frame_spectator (P : Matrix D D K) (r : ℕ)
    (U : Matrix D ((A × B) × Fin r) K) (V : Matrix ((A × B) × Fin r) D K)
    (uv : U * V = P) (vu : V * U = 1)
    (full : P.rank = Fintype.card A * Fintype.card B)
    (positive : 0 < Fintype.card A * Fintype.card B) : r = 1 := by
  have rank := rank_of_paired_frame uv vu
  rw [full,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at rank
  have identity : (Fintype.card A * Fintype.card B) * r =
      (Fintype.card A * Fintype.card B) * 1 := by simpa using rank.symm
  exact Nat.eq_of_mul_eq_mul_left positive identity

/-- The spectator multiplicity of one slot is determined by the
dimension of the active sector and the slot alphabet. -/
theorem simple_units_multiplicity [Nonempty D] [Nonempty A]
    {p m : ℕ} [CharP K p] (large : Fintype.card D < p)
    (U : A → A → Matrix D D K) (unital : SimpleUnits U)
    (pieces : Pieces (fun _ : Unit => U) (fun _ => m))
    (bounded : m ≤ Fintype.card D) :
    Fintype.card D = Fintype.card A * m := by
  let a : A := Classical.choice inferInstance
  obtain ⟨E,F,frame⟩ := pieces.tensor_frame_of_multiplicity large () a bounded
  have block : Pieces.block (fun _ : Unit => U) () = (1 : Matrix D D K) := unital.one
  rw [block] at frame
  have dim := rank_of_paired_frame frame.project frame.inverse
  simpa only [Matrix.rank_one,Fintype.card_prod,Fintype.card_fin] using dim

end Holant.Oracle.Chart
