import Framework.Lines

/-! Pairing a tensor of arbitrary even arity. One pair is left open.
The other pairs are indexed by an arbitrary finite set, including ∅. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.CapBasis
open Matrix
variable {K D I : Type} [Field K] [Fintype D] [Fintype I] [DecidableEq I]
variable (B : CapBasis K D I)

def synth : Matrix (D × D) I K := Matrix.of fun p j => B.L j p.1 p.2
def analysis : Matrix I (D × D) K := Matrix.of fun j p => B.dual j p.1 p.2

theorem analysis_synth : B.analysis * B.synth = 1 := by
  ext i j
  have h := B.delta i j
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply] at h
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simpa [analysis,synth,Matrix.one_apply,eq_comm] using h

theorem synth_analysis [DecidableEq D] : B.synth * B.analysis = 1 := by
  have h : Fintype.card I = Fintype.card (D × D) := by simp [B.card,sq]
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h)).mp B.analysis_synth

variable (S : Type) [Fintype S] [DecidableEq S]
def tensor {X Y : Type} (M : Matrix X Y K) :
    Matrix (S → X) (S → Y) K := Matrix.of fun x y => ∏ a, M (x a) (y a)

theorem tensor_mul {X Y Z : Type} [Fintype Y] (M : Matrix X Y K) (N : Matrix Y Z K) :
    tensor S (M*N) = tensor S M * tensor S N := by
  ext i j
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

omit [DecidableEq S] in
theorem tensor_one (X : Type) [DecidableEq X] :
    tensor S (1 : Matrix X X K) = 1 := by
  ext i j
  simp only [tensor,Matrix.of_apply,Matrix.one_apply,Fintype.prod_boole,← funext_iff]

variable {S} [DecidableEq D]

def array (M : Matrix (S → D × D) (D × D) K) :=
  tensor S B.analysis * M * B.analysisᵀ

def capRest (M : Matrix (S → D × D) (D × D) K) (s : S → I) : Matrix D D K :=
  Matrix.of fun i j => (tensor S B.analysis * M) s (i,j)

/-- The array row is exactly the list of coordinates of the remaining
binary tensor after the indicated actual cap contractions. -/
theorem residual_eq (M : Matrix (S → D × D) (D × D) K) (s : S → I) :
    B.residual (B.array M) s = B.capRest M s := by
  have h : B.array M * B.synthᵀ = tensor S B.analysis * M := by
    rw [array,Matrix.mul_assoc,← Matrix.transpose_mul,synth_analysis,transpose_one,
      Matrix.mul_one]
  ext i j
  have w := congrFun (congrFun h s) (i,j)
  simpa only [residual,capRest,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,transpose_apply,synth,Matrix.of_apply] using w

theorem rebuild (M : Matrix (S → D × D) (D × D) K) :
    tensor S B.synth * B.array M * B.synthᵀ = M := by
  rw [array,← Matrix.mul_assoc,← Matrix.mul_assoc,← tensor_mul,synth_analysis,
    tensor_one,Matrix.one_mul,Matrix.mul_assoc,← Matrix.transpose_mul,synth_analysis,
    transpose_one,Matrix.mul_one]

theorem array_rank (M : Matrix (S → D × D) (D × D) K) :
    (B.array M).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h := (Matrix.rank_mul_le_left (tensor S B.synth * B.array M) B.synthᵀ).trans
      (Matrix.rank_mul_le_right _ _)
    rwa [B.rebuild M] at h

/-- Rank in the original state coordinates, computed by counting labels
on the last paired position. -/
theorem pair_rank [Nonempty I] (M : Matrix (S → D × D) (D × D) K)
    (caps : ∀ s : S → I, ∃ (j : I) (a : K), B.capRest M s = a • B.L j) :
    M.rank = Nat.card {j : I // ∃ s, B.array M s j ≠ 0} := by
  rw [← B.array_rank M]
  exact B.rank_readout _ (fun s => by rw [B.residual_eq]; exact caps s)

end Holant.Framework.CapBasis
