import Holant.ClassicalPeriodEstimate

/-! All realized cut powers divide one exponent depending only on the
alphabet size and the prescribed external multipliers. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical

def uniformPower (d scale toral : ℕ) : ℕ :=
  (exponent (d*d) * scale * ((d*d)^(d*d)) * ((d*d)^d) * d.factorial * toral).factorial

theorem uniformPower_pos (d scale toral : ℕ) : 0 < uniformPower d scale toral := Nat.factorial_pos _

theorem Periodic.divides_uniformPower {C D J : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Nonempty D] [Fintype J] [DecidableEq J] {G : Bundle C} {S : Set (Gate G D)}
    {U : Placement C D (D × D)} {P : J → Op (D × D)}
    {r : J → J → Map (D × D) (D × D) → Prop} {scale e n : ℕ}
    (w : Periodic S U P r scale) (hscale : 0 < scale) (he : 0 < e) (hn : 0 < n)
    (hJ : Fintype.card J ≤ Fintype.card D)
    (hb : n ≤ Fintype.card (D × D) ^ Fintype.card J) :
    w.power*n*(Fintype.card D).factorial*e ∣ uniformPower (Fintype.card D) scale e := by
  have hD : 0 < Fintype.card (D × D) := Fintype.card_pos
  have hb' := hb.trans (Nat.pow_le_pow_right hD hJ)
  apply Nat.dvd_factorial (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (w.positive hscale) hn) (Nat.factorial_pos _)) he)
  rw [show Fintype.card D * Fintype.card D = Fintype.card (D × D) by rw [Fintype.card_prod]]
  exact Nat.mul_le_mul_right e (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ w.bound) hb'))

end Holant.Pauli.Route
