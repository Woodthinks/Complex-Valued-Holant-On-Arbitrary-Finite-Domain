import Holant.OrbitLimit
import Holant.MomentGrid
import Mathlib.Topology.Algebra.Star.Unitary

/-! Overlaps and orbit distance for two paired unitary actions. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open _root_.Holant.Directed

variable {D : Type} [Fintype D]

def hsPair (T S : Four D) := ∑ x, star (T x) * S x

theorem pair_self (T : Four D) : hsPair T T = (energy T : ℂ) := by
  simp only [hsPair,energy,Complex.ofReal_sum,Complex.star_def,mul_comm,Complex.mul_conj]

theorem pair_smul (T S : Four D) (c : ℂ) : hsPair T (c • S) = c * hsPair T S := by
  simp only [hsPair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_re (T S : Four D) :
    energy (S-T) = energy T + energy S - 2 * (hsPair T S).re := by
  simp only [energy,hsPair,Complex.re_sum,Pi.sub_apply,Complex.normSq_sub,Complex.star_def]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_comm, add_comm]
  rw [← Finset.sum_mul, ← Finset.sum_sub_distrib, mul_comm _ (2 : ℝ)]

theorem pair_bound (T S : Four D) (h : energy S ≤ energy T) : ‖hsPair T S‖ ≤ energy T := by
  have ht : ‖hsPair T S‖ ≤ ∑ x, (Complex.normSq (T x) + Complex.normSq (S x)) / 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul,norm_star,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖T x‖ - ‖S x‖)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at ht
  unfold energy at *
  linarith

variable [DecidableEq D]

abbrev K (D : Type) [Fintype D] [DecidableEq D] := Bool → Rot D

theorem rot_one (T : Four D) : rotate (1 : K D) T = T := by
  have h (i : Bool) : unit ((1 : K D) i) = identity := by
    apply direct_inj
    rw [direct_identity]
    rfl
  simp only [rotate,h,act_identity]

theorem rot_mul (u v : K D) (T : Four D) :
    rotate (u * v) T = rotate u (rotate v T) := (rotate_mul _ _ _).symm

theorem rot_inv (u : K D) (T : Four D) : rotate u⁻¹ (rotate u T) = T := rotate_inv u T

theorem rot_smul (u : K D) (T : Four D) (c : ℂ) :
    rotate u (c • T) = c • rotate u T := by
  funext x
  simp only [rotate,act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem pair_move (u : K D) (T S : Four D) :
    hsPair T (rotate u S) = hsPair (rotate u⁻¹ T) S := by
  have he (p : Port) (i j : D) :
      star (kernel (fun a => unit ((u⁻¹) a)) p j i) =
      kernel (fun a => unit (u a)) p i j := by
    rcases p with ⟨a,_|_⟩
    · change star (star (u a i j)) = u a i j
      exact star_star _
    · change star (star (star (u a i j))) = star (u a i j)
      exact star_star _
  simp only [hsPair,rotate,act,star_sum,star_mul,star_prod,he,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem pair_rot (u : K D) (T S : Four D) : hsPair (rotate u T) (rotate u S) = hsPair T S := by
  rw [pair_move,rot_inv]

def overlap (T S : Four D) (g : K D) : ℂ := hsPair T (rotate g S)

theorem overlap_cont (T S : Four D) : Continuous (overlap T S) := by
  have h : Continuous (fun g : K D => rotate g S) :=
    rotate_continuous.comp (continuous_id.prodMk continuous_const)
  unfold overlap hsPair
  apply continuous_finsetSum
  exact fun x _ => continuous_const.mul ((continuous_apply x).comp h)

theorem overlap_bound (T S : Four D) (h : energy S ≤ energy T) (u : K D) :
    ‖overlap T S u‖ ≤ energy T :=
  pair_bound _ _ (by rwa [rotate_energy])

def gap (T : Four D) (u : K D) := energy T - (overlap T T u).re

theorem gap_eq (T : Four D) (u v : K D) :
    2 * gap T (v⁻¹ * u) = energy (rotate u T - rotate v T) := by
  rw [pair_re, rotate_energy, rotate_energy, gap,overlap,rot_mul,
    pair_move v⁻¹ T (rotate u T),inv_inv]
  ring

theorem gap_energy (T : Four D) (u : K D) :
    2 * gap T u = energy (rotate u T - T) := by
  simpa only [inv_one,one_mul,rot_one] using gap_eq T u 1

theorem gap_zero (T : Four D) (u : K D) : gap T u = 0 ↔ rotate u T = T := by
  rw [← sub_eq_zero (a := rotate u T),← energy_eq_zero_iff, ← gap_energy]
  simp

theorem gap_nonneg (T : Four D) (u : K D) : 0 ≤ gap T u :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (overlap_bound T T le_rfl u))

theorem gap_cont (T : Four D) : Continuous (gap T) :=
  continuous_const.sub (Complex.continuous_re.comp (overlap_cont T T))

end Holant.Gauge
