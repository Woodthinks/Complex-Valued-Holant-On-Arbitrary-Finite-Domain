import Holant.ChannelOrthogonal

/-!
# Recovery of the equal-label subspace

Rearranging the orthogonal projection yields a weighted swap of shared
matrix units. Squaring and taking its support forgets the multiplicity
weights and produces the equal-label projector on two entire wires.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Interpolation
open scoped Kronecker

def shuffle (M : Op (X × X)) : Op (X × X) :=
  Matrix.of fun p q => M (p.1,q.1) (q.2,p.2)

def unshuffle (M : Op (X × X)) : Op (X × X) :=
  Matrix.of fun p q => M (p.1,q.2) (p.2,q.1)

omit [Fintype X] in
theorem shuffle_unshuffle (M : Op (X × X)) : shuffle (unshuffle M) = M := rfl

omit [Fintype X] in
theorem unshuffle_shuffle (M : Op (X × X)) : unshuffle (shuffle M) = M := rfl

omit [Fintype X] in
theorem shuffle_sum (M : K → Op (X × X)) : shuffle (∑ k, M k) = ∑ k, shuffle (M k) := by
  ext i j
  simp only [shuffle,Matrix.of_apply,Matrix.sum_apply]

omit [Fintype X] in
theorem unshuffle_sum (M : K → Op (X × X)) : unshuffle (∑ k, M k) = ∑ k, unshuffle (M k) := by
  ext i j
  simp only [unshuffle,Matrix.of_apply,Matrix.sum_apply]

omit [Fintype X] in
theorem shuffle_smul (c : ℂ) (M : Op (X × X)) : shuffle (c • M) = c • shuffle M := rfl

omit [Fintype X] in
theorem shuffle_outer (A : Op X) : shuffle (outer A) = A ⊗ₖ Aᴴ := rfl

namespace Corners.Chart

variable [DecidableEq X] {A : SA X} {D : Op X} {L : Labels} (C : Chart A D L)

def swap (i : L.Index) :=
  ∑ a : L.Row i, ∑ b : L.Row i, C.unit i a b ⊗ₖ C.unit i b a

def pair (i : L.Index) := C.central i ⊗ₖ C.central i

theorem rotate_orthogonal : shuffle C.orthogonal =
    ∑ i, (C.multiplicity i)⁻¹ • C.swap i := by
  simp only [orthogonal,swap,shuffle_sum,shuffle_smul,shuffle_outer,C.unit_star,Finset.smul_sum]

theorem unit_cross {i j : L.Index} (hne : i ≠ j) (a b : L.Row i) (c d : L.Row j) :
    C.unit i a b * C.unit j c d = 0 := by
  have hl := (C.unit_leg i a b).right
  have hr := (C.unit_leg j c d).left
  have hz := C.orth ⟨i,b⟩ ⟨j,c⟩ (fun he => hne (congrArg Sigma.fst he))
  calc
    _ = C.unit i a b * C.P ⟨i,b⟩ * (C.P ⟨j,c⟩ * C.unit j c d) := by rw [hl,hr]
    _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (C.P ⟨i,b⟩),hz,Matrix.mul_zero,
      Matrix.zero_mul]

theorem swap_cross {i j : L.Index} (hne : i ≠ j) : C.swap i * C.swap j = 0 := by
  simp only [swap,Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_kronecker_mul,
    C.unit_cross hne,Matrix.zero_kronecker,Finset.sum_const_zero]

theorem swap_tensor (i : L.Index) (c d : L.Row i) :
    C.swap i * (C.unit i c d ⊗ₖ C.unit i d c) = C.P ⟨i,d⟩ ⊗ₖ C.P ⟨i,c⟩ := by
  simp only [swap,Matrix.sum_mul,← Matrix.mul_kronecker_mul, C.unit_mul]
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
    · simp [C.unit_self]
    · intro b _ hbc
      simp [hbc]
  · intro a _ had
    simp [had]

theorem swap_square (i : L.Index) : C.swap i * C.swap i = C.pair i := by
  conv => lhs; arg 2; rw [swap]
  simp only [Matrix.mul_sum,C.swap_tensor]
  ext ⟨u,v⟩ ⟨a,b⟩
  simp only [pair,central,Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum,Finset.sum_mul]

theorem central_disjoint {i j : L.Index} (hne : i ≠ j) : C.central i * C.central j = 0 := by
  simpa only [Matrix.mul_one] using C.central_cross hne A.one_mem

theorem pair_square (i : L.Index) : C.pair i * C.pair i = C.pair i := by
  rw [pair,← Matrix.mul_kronecker_mul,(C.central_projection i).idem]

theorem pair_cross {i j : L.Index} (hne : i ≠ j) : C.pair i * C.pair j = 0 := by
  rw [pair,pair,← Matrix.mul_kronecker_mul,C.central_disjoint hne,Matrix.zero_kronecker]

theorem pair_pos (i : L.Index) : (C.pair i).PosSemidef :=
  (C.central_projection i).positive.kronecker (C.central_projection i).positive

def matchedPairs (w : L.Index → ℂ) := ∑ i, w i • C.pair i

theorem matchedPairs_mul (v w : L.Index → ℂ) :
    C.matchedPairs v * C.matchedPairs w = C.matchedPairs (v * w) := by
  rw [matchedPairs,matchedPairs,matchedPairs,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.smul_mul,Matrix.mul_smul,C.pair_square,smul_smul,Pi.mul_apply]
  · intro j _ hji
    rw [Matrix.smul_mul,Matrix.mul_smul,C.pair_cross (Ne.symm hji),smul_zero,smul_zero]

theorem rotated_square : shuffle C.orthogonal * shuffle C.orthogonal =
    C.matchedPairs (fun i => (C.multiplicity i)⁻¹ ^ 2) := by
  rw [C.rotate_orthogonal,matchedPairs,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.smul_mul,Matrix.mul_smul,C.swap_square,smul_smul,sq]
  · intro j _ hji
    rw [Matrix.smul_mul,Matrix.mul_smul,C.swap_cross (Ne.symm hji),smul_zero,smul_zero]

theorem rotated_square_pos : (shuffle C.orthogonal * shuffle C.orthogonal).PosSemidef := by
  rw [C.rotated_square]
  exact Matrix.posSemidef_sum _ fun i _ => (C.pair_pos i).smul
    (pow_nonneg (inv_nonneg.mpr (C.multiplicity_pos i).le) _)

def equalLabels := ∑ i, C.pair i

theorem equalLabels_eq : C.equalLabels = C.matchedPairs 1 := by
  simp only [equalLabels,matchedPairs,Pi.one_apply,one_smul]

theorem equalLabels_support :
    SupportOf (shuffle C.orthogonal * shuffle C.orthogonal) C.equalLabels := by
  rw [C.rotated_square,C.equalLabels_eq]
  refine ⟨?_,?_,?_⟩
  · rw [← C.equalLabels_eq]
    exact (Matrix.posSemidef_sum _ fun i _ => C.pair_pos i).isHermitian.eq
  · rw [C.matchedPairs_mul,one_mul]
  · intro B hb
    have he : C.matchedPairs (fun i => C.multiplicity i ^ 2) *
        C.matchedPairs (fun i => (C.multiplicity i)⁻¹ ^ 2) = C.matchedPairs 1 := by
      rw [C.matchedPairs_mul]
      apply congrArg C.matchedPairs
      funext i
      rw [Pi.mul_apply,Pi.one_apply, ← mul_pow, mul_inv_cancel₀ (C.multiplicity_pos i).ne', one_pow]
    rw [← he,Matrix.mul_assoc,hb,Matrix.mul_zero]

theorem equalLabels_hull :
    pack C.equalLabels ∈ hull (positivePowers (shuffle C.orthogonal * shuffle C.orthogonal)) :=
  C.equalLabels_support.mem_hull C.rotated_square_pos

end Corners.Chart
end Holant.Channel