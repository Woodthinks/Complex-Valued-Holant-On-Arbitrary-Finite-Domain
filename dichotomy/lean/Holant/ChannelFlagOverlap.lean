import Holant.ChannelFlagTilt

/-!
# Strict comparison of two spectral logarithms

To compare singular densities we extend the logarithm below the finite
set of positive eigenvalues. Unitary overlaps express the trace pairing
as a sum of nonnegative real numbers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)

omit [DecidableEq D] in
theorem lower_price (p q : D → ℝ) :
    ∃ r, (∀ i, r < Real.log (p i)) ∧ (∀ i, r < Real.log (q i)) := by
  let a := ∑ i, |Real.log (p i)|
  let b := ∑ i, |Real.log (q i)|
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have he (z : D → ℝ) (i : D) : -Real.log (z i) ≤ ∑ j, |Real.log (z j)| :=
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun j => |Real.log (z j)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact ⟨-a - b - 1,fun i => by linarith [show -Real.log (p i) ≤ a from he p i],
    fun i => by linarith [show -Real.log (q i) ≤ b from he q i]⟩

theorem price_lt {x y r : ℝ} (hx : 0 ≤ x) (h : x < y) (hr : r < Real.log y) :
    price r x < price r y := by
  have hy : 0 < y := hx.trans_lt h
  rw [price,price,ite_eq_right hy.ne']
  rcases hx.eq_or_lt with h₀|h₀
  · rwa [ite_eq_left h₀.symm]
  rw [ite_eq_right h₀.ne']
  exact Real.strictMonoOn_log h₀ hy h

theorem price_pos {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : r < Real.log x) (hq : r < Real.log y) (he : x ≠ y) :
    0 < (price r x - price r y) * (x - y) := by
  rcases he.lt_or_gt with h|h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (price_lt hx h hq)) (sub_neg.mpr h)
  exact mul_pos (sub_pos.mpr (price_lt hy h hp)) (sub_pos.mpr h)

def turn (V W : Rot D) (A : M D) : M D := V.valᴴ * A * W.val

theorem turn_pair (V W : Rot D) (A B : M D) :
    pair (turn V W A) (turn V W B) = pair A B := by
  have hv : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
  have hw : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.property
  rw [pair_eq,pair_eq,turn,turn,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.val V.valᴴ,hv,Matrix.one_mul,Matrix.trace_mul_comm,
    Matrix.mul_assoc,Matrix.mul_assoc,hw,Matrix.mul_one]

theorem turn_zero (V W : Rot D) (A : M D) (h : turn V W A = 0) : A = 0 := by
  have hv : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
  have hw : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.property
  have he := congrArg (fun M => V.val * M * W.valᴴ) h
  simp only [turn,Matrix.mul_assoc,hw,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at he
  rwa [← Matrix.mul_assoc,hv,Matrix.one_mul] at he

theorem turn_entry (V W : Rot D) (p q : D → ℝ) (i j : D) :
    turn V W (realRotate V p - realRotate W q) i j =
      ((p i - q j : ℝ) : ℂ) * (V.valᴴ * W.val) i j := by
  have hv : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have hw : W.valᴴ * W.val = 1 := Matrix.mem_unitaryGroup_iff'.mp W.property
  simp only [turn,realRotate,rotateDiagonal,Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hw,Matrix.mul_one]
  rw [← Matrix.mul_assoc V.valᴴ V.val,hv,Matrix.one_mul,← Matrix.mul_assoc V.valᴴ W.val]
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
  ring

theorem scalar_pair (x y : ℝ) (z : ℂ) :
    (star ((x:ℂ)*z) * ((y:ℂ)*z)).re = x*y*Complex.normSq z := by
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,
    show (starRingEnd ℂ) z * x * (y*z) = ((x*y:ℝ):ℂ)*(z*(starRingEnd ℂ) z) by
      rw [Complex.ofReal_mul]; ring,
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

end Holant.Many.Restart