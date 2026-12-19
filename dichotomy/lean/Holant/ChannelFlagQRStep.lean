import Holant.ChannelFlagShear

/-!
# Orthogonal elimination along a weighted filtration

The pivot has largest weight among the remaining rows. Its removal
uses a triangular update that preserves every coordinate block.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Triangular

open Matrix Finset Fiber
open scoped Classical ComplexConjugate

variable {D : Type} [Fintype D] [DecidableEq D] {p : D → D} {w : D → ℝ}

section
variable {K : Type} [Field K] {A B : (Matrix D D K)ˣ}

def flip (A : (Matrix D D K)ˣ) : (Matrix D D K)ˣ :=
  ⟨A.valᵀ,A.invᵀ,by rw [← transpose_mul,A.inv_val,transpose_one],
    by rw [← transpose_mul,A.val_inv,transpose_one]⟩

omit [DecidableEq D] in
theorem stays_mul {X Y : Matrix D D K} (hx : Stays p X) (hy : Stays p Y) :
    Stays p (X*Y) := by
  intro i j h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (hx i k (left_ne_zero_of_mul hk)).trans (hy k j (right_ne_zero_of_mul hk))

theorem block_mul (ha : Preserves p A) (hb : Preserves p B) : Preserves p (A*B) :=
  ⟨stays_mul ha.1 hb.1,stays_mul hb.2 ha.2⟩

omit [Fintype D] in
theorem stays_one : Stays p (1 : Matrix D D K) := by
  intro i j h
  by_cases e : i = j
  · rw [e]
  · simp [e] at h

theorem block_one : Preserves p (1 : (Matrix D D K)ˣ) := ⟨stays_one,stays_one⟩

end

def dot (A : (Matrix D D ℂ)ˣ) := A.val * A.valᴴ

def squareSize (A : (Matrix D D ℂ)ˣ) (i : D) := ∑ j, Complex.normSq (A.val i j)

theorem dot_diag (A : (Matrix D D ℂ)ˣ) (i : D) :
    dot A i i = (squareSize A i : ℂ) := by
  simp only [dot,squareSize,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem squareSize_pos (A : (Matrix D D ℂ)ˣ) (i : D) : 0 < squareSize A i := by
  have h : (A.val * A.inv) i i ≠ 0 := by rw [A.val_inv,one_apply_eq]; exact one_ne_zero
  obtain ⟨j,hj,e⟩ := exists_ne_zero_of_sum_ne_zero h
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j,hj,
    Complex.normSq_pos.mpr (left_ne_zero_of_mul e)⟩

theorem dot_nz (A : (Matrix D D ℂ)ˣ) (i : D) : dot A i i ≠ 0 := by
  rw [dot_diag]
  exact Complex.ofReal_ne_zero.mpr (squareSize_pos A i).ne'

theorem dot_symm (A : (Matrix D D ℂ)ˣ) (i j : D) : dot A i j = star (dot A j i) := by
  change dot A i j = (dot A)ᴴ i j
  simp only [dot,conjTranspose_mul,conjTranspose_conjTranspose]

theorem dot_blocks {A : (Matrix D D ℂ)ˣ} (h : Preserves p A) : Stays p (dot A) := by
  refine stays_mul h.1 (fun i j e => (h.1 j i ?_).symm)
  intro he
  simp [he] at e

def factor (A : (Matrix D D ℂ)ˣ) (i j : D) :=
  if j = i then 0 else dot A j i / dot A i i

def pivot (A : (Matrix D D ℂ)ˣ) (i : D) := flip (clean i (factor A i) (by simp [factor]))

theorem pivot_dot (A : (Matrix D D ℂ)ˣ) (i j k : D) :
    ((pivot A i).val * dot A) j k = dot A j k - factor A i j * dot A i k := by
  change ((((1 : Matrix D D ℂ) - shear i (factor A i))ᵀ * dot A) : Matrix D D ℂ) j k = _
  rw [transpose_sub,transpose_one,sub_mul,one_mul,Matrix.sub_apply]
  simp [shear,Matrix.mul_apply]


end Triangular
end Holant.Channel.Filtration