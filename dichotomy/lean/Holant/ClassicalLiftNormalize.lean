import Holant.ClassicalLiftGate

/-!
# Simultaneous normalization of nonzero test blocks

The first partial trace of each correctly normalized test is an
orthogonal projector. Its inverse on the support removes any positive
multiple introduced by spectator dimensions or branch weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

open Mixing Conditional Display Physical

variable {C D X Y A J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {B : Cook.Directed.Bundle C} {S : Set (Gate B D)}
  [Fintype J] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {P : Placement C D A} {Q : Placement C D X} {R : Placement C D Y} {E : J → Op A}

structure Shape (T : Op (X × Y)) : Prop where
  pos : (left T).PosSemidef
  idem : left T * left T = left T
  fixed : (left T ⊗ₖ (1 : Op Y)) * T = T

omit [DecidableEq X] in
theorem Shape.zero : Shape (0 : Op (X × Y)) := by
  have e : left (0 : Op (X × Y)) = 0 := by ext; simp [left]
  exact ⟨by rw [e]; exact Matrix.PosSemidef.zero,by rw [e,Matrix.zero_mul],by rw [Matrix.mul_zero]⟩

omit [DecidableEq X] in
theorem Shape.positive {T : Op (X × Y)} (h : Shape T) {z : ℂ} (hz : 0 < z) :
    (left (z • T)).PosSemidef := by
  rw [left_smul]
  exact h.pos.smul hz.le

theorem Shape.remove {T : Op (X × Y)} (h : Shape T) {z : ℂ} (hz : 0 < z) :
    (powerAt (h.positive hz) (-1) ⊗ₖ (1 : Op Y)) * (z • T) = T := by
  have he : SupportOf (left (z • T)) (left T) := by
    refine ⟨h.pos.isHermitian.eq,?_,?_⟩
    · rw [left_smul,Matrix.mul_smul,h.idem]
    intro U hu
    rw [left_smul,Matrix.smul_mul] at hu
    exact (smul_eq_zero.mp hu).resolve_left hz.ne'
  have e : powerAt (h.positive hz) (-1) * left (z • T) = left T := by
    calc
      _ = powerAt (h.positive hz) (-1) * powerAt (h.positive hz) 1 := by rw [powerAt_one]
      _ = _ := by rw [powerAt_mul,neg_add_cancel,← he.eq_powerAt]
  calc
    _ = (powerAt (h.positive hz) (-1) ⊗ₖ (1 : Op Y)) *
        ((left (z • T) ⊗ₖ (1 : Op Y)) * T) := by
      apply congrArg ((powerAt (h.positive hz) (-1) ⊗ₖ (1 : Op Y)) * ·)
      rw [left_smul,Matrix.smul_kronecker,Matrix.smul_mul,h.fixed]
    _ = T := by rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,e,Matrix.one_mul,h.fixed]

theorem normalize (H : Physical S) (code : Code S P E)
    {L T : J → Op (X × Y)}
    (hl : (P.pair (Q.pair R)).Allows S (Register.control E L))
    (h : ∀ j, Shape (T j))
    (hL : ∀ j, ∃ z : ℂ, 0 < z ∧ L j = z • T j) :
    (P.pair (Q.pair R)).Allows S (Register.control E T) := by
  choose z hz he using hL
  have hp (j : J) : (left (L j)).PosSemidef := by
    rw [he]
    exact (h j).positive (hz j)
  have hg := powered H code.sectors hp (Spread.close hl) (-1)
  have hw : R.Allows S 1 := Placement.allows_one H.identity H.ports
  have hb := (fiber H code.sectors hg (Route.independent H code hw)).mul hl
  rw [code.sectors.mul] at hb
  have eq (j : J) :
      (powerAt (hp j) (-1) ⊗ₖ (1 : Op Y)) * L j = T j := by
    rw [History.power_eq (hp j) ((h j).positive (hz j)) (congrArg left (he j)),he]
    exact (h j).remove (hz j)
  simp only [eq] at hb
  exact hb

end Slot.Hilbert

end Holant.Pauli

