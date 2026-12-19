import Holant.ManyTurn

/-! Matrix coefficients of the product of local unitary groups. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem turn_smul (u : Compact C D) (T : Op C D) (c : ℂ) :
    turn u (c • T) = c • turn u T := by simp only [turn,mul_smul_comm,smul_mul_assoc]

def overlap (T S : Op C D) (g : Compact C D) : ℂ := pair T (turn g S)

theorem overlap_cont (T S : Op C D) : Continuous (overlap T S) := by
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul ((turn_cont S).matrix_elem x y)

theorem overlap_bound (T S : Op C D) (h : normSq S ≤ normSq T) (u : Compact C D) :
    ‖overlap T S u‖ ≤ normSq T :=
  pair_bound _ _ (by rwa [norm_turn])

def gap (T : Op C D) (u : Compact C D) := normSq T - (overlap T T u).re

theorem gap_eq (T : Op C D) (u v : Compact C D) :
    2 * gap T (v⁻¹ * u) = normSq (turn u T - turn v T) := by
  rw [pair_re, norm_turn, norm_turn, gap,overlap,turn_mul,
    pair_move v⁻¹ T (turn u T),inv_inv]
  ring

theorem gap_norm (T : Op C D) (u : Compact C D) :
    2 * gap T u = normSq (turn u T - T) := by
  simpa only [inv_one,one_mul,turn_one] using gap_eq T u 1

theorem gap_zero (T : Op C D) (u : Compact C D) : gap T u = 0 ↔ turn u T = T := by
  rw [← sub_eq_zero (a := turn u T),← norm_zero, ← gap_norm]
  simp

theorem gap_nonneg (T : Op C D) (u : Compact C D) : 0 ≤ gap T u :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (overlap_bound T T le_rfl u))

theorem gap_cont (T : Op C D) : Continuous (gap T) :=
  continuous_const.sub (Complex.continuous_re.comp (overlap_cont T T))

end Holant.Many
