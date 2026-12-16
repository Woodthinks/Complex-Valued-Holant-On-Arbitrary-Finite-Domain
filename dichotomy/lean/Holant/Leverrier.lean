import Holant.ElementarySym
import Holant.ChannelProjectors

/-! Division-free Le Verrier matrices over an arbitrary commutative ring.
For a unitarily diagonalizable complex matrix they give a right inverse on
the image after one scalar division. No pivot or independence hypothesis
is imposed on the list of samples. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Leverrier

open Matrix Holant.Gauge Holant.Channel.Corners

variable {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]

def stage (M : Matrix I I A) : ℕ → Matrix I I A
  | 0 => 1
  | k+1 => trace (M * stage M k) • (1 : Matrix I I A) -
      ((k+1 : ℕ) : A) • (M * stage M k)

def pivot (M : Matrix I I A) (k : ℕ) := trace (M * stage M k)

theorem map_stage (φ : A →+* ℂ) (M : Matrix I I A) (k : ℕ) :
    φ.mapMatrix (stage M k) = stage (φ.mapMatrix M) k := by
  have h (c : A) (Y : Matrix I I A) :
      φ.mapMatrix (c • Y) = φ c • φ.mapMatrix Y := by
    ext i j
    exact map_mul φ _ _
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    rw [stage,stage,map_sub,h,h,map_one,map_natCast,map_mul,ih]
    have he (Y : Matrix I I A) : φ (trace Y) = trace (φ.mapMatrix Y) := by
      simp [trace,map_sum]
    rw [he,map_mul,ih]

theorem map_pivot (φ : A →+* ℂ) (M : Matrix I I A) (k : ℕ) :
    φ (pivot M k) = pivot (φ.mapMatrix M) k := by
  have he (Y : Matrix I I A) : φ (trace Y) = trace (φ.mapMatrix Y) := by
    simp [trace,map_sum]
  rw [pivot,he,map_mul,map_stage,pivot]

variable (U : Rot I) (x : I → ℂ)

theorem rotate_trace : trace (rotateDiagonal U x) = ∑ i, x i := by
  rw [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.trace_diagonal]

def diagonalStage (x : I → ℂ) (k : ℕ) (i : I) :=
  (k.factorial : ℂ) * sym x k (Finset.univ.erase i)

theorem trace_formula (k : ℕ) :
    trace (rotateDiagonal U x * rotateDiagonal U (diagonalStage x k)) =
      ((k+1).factorial : ℂ) * sym x (k+1) Finset.univ := by
  rw [rotateDiagonal_mul,rotate_trace,Nat.factorial_succ,Nat.cast_mul, mul_comm _ (k.factorial : ℂ),
    mul_assoc,← marked_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply,diagonalStage,mul_left_comm]

theorem stage_formula (k : ℕ) :
    stage (rotateDiagonal U x) k = rotateDiagonal U (diagonalStage x k) := by
  induction k with
  | zero =>
    have he : diagonalStage x 0 = 1 := by ext i; simp [diagonalStage,sym_zero]
    rw [stage,he,rotateDiagonal_one]
  | succ k ih =>
    rw [stage,ih,trace_formula,rotateDiagonal_mul,
      ← rotateDiagonal_one U,← rotateDiagonal_smul,← rotateDiagonal_smul,← rotateDiagonal_sub]
    apply congrArg
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,Pi.mul_apply,diagonalStage,
      mul_one,Nat.factorial_succ,Nat.cast_mul,← sym_step x Finset.univ (Finset.mem_univ i)]
    ring

theorem pivot_formula (k : ℕ) :
    pivot (rotateDiagonal U x) k = ((k+1).factorial : ℂ) * sym x (k+1) Finset.univ := by
  rw [pivot,stage_formula,trace_formula]

theorem last_pivot {k : ℕ} (hk : k+1 = (live x).card) :
    pivot (rotateDiagonal U x) k ≠ 0 := by
  rw [pivot_formula,hk]
  exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') (sym_rank_ne x)

theorem past_pivot {k : ℕ} (hk : (live x).card ≤ k) :
    pivot (rotateDiagonal U x) k = 0 := by
  rw [pivot_formula,sym_vanish x (by simpa using Nat.lt_succ_of_le hk),mul_zero]

theorem stage_annihilates :
    stage (rotateDiagonal U x) (live x).card * rotateDiagonal U x = 0 := by
  have h : diagonalStage x (live x).card * x = 0 := by
    ext i
    rw [Pi.mul_apply,Pi.zero_apply,diagonalStage,mul_assoc,mul_comm _ (x i),sym_drop,mul_zero]
  rw [stage_formula,rotateDiagonal_mul,h,rotateDiagonal_zero]

end Holant.Leverrier
