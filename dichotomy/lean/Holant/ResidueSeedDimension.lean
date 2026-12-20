import Holant.ResidueTerminalVisitBranchWord

/-! Every padded letter has dimension between one and the domain size. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open scoped Classical

variable {D : Type} [Fintype D] [Nonempty D]
  {t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)}

theorem letter_dimension (i : Axis (D := D) t) :
    Fintype.card (Letter (D := D) t i) ≤ Fintype.card D := by
  rw [Fintype.card_fin]
  exact max_le Fintype.card_pos (Nat.le_of_lt_succ (slotShape (D := D) t i.1 i.2).isLt)

theorem letter_unit {k : Type} [Field k] {p : ℕ} [CharP k p]
    (small : Fintype.card D < p) (i : Axis (D := D) t) :
    (Fintype.card (Letter (D := D) t i) : k) ≠ 0 := by
  intro z
  have pos : 0 < Fintype.card (Letter (D := D) t i) := by
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact ((letter_dimension i).trans_lt small).not_ge
    (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff k p _).mp z))

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
