import Holant.ClassicalMass

/-!
# Uniform spectra of controlled families

Positive branches are either orthogonal or proportional. When they
sum to a matrix with known spectrum, a branch is the compression
of that sum to its own support times the ratio of two traces.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Filtration.Spectra

variable {X I B : Type} [Fintype X] [Fintype I] [Fintype B]
  [DecidableEq X] [DecidableEq I] [DecidableEq B]
  {E : I → Op B} {M : I → Op X} {P R : Op X}
  {n : ℕ} {L K : Set ℂ}

theorem in_block (hr : R.PosSemidef) (hl : In L R) (he : Commute R P)
    (hp : P * P = P) : In L (P * R) := by
  obtain ⟨F,w,rfl⟩ := HasFrame hr
  intro z hz hn
  let A := fun i => P * (w i • F.unit i i)
  have h1 : ∑ i, A i = P * F.diagonal w := (Matrix.mul_sum _ _ _).symm
  have h2 (i : X) : P * F.diagonal w * A i = w i • A i := by
    rw [← he.eq,show A i = P * (w i • F.unit i i) from rfl,
      ← Matrix.mul_assoc,Matrix.mul_assoc (F.diagonal w) P P,hp,he.eq,Matrix.mul_assoc,
      Matrix.mul_smul _ (w i),F.diagonal_mul]
    simp only [Matrix.mul_smul]
  obtain ⟨i,rfl⟩ := spectrum_sum _ _ _ h1 h2 hz hn
  exact hl _ (Filtration.ReplayOp.frame_spectrum F _ i) hn

omit [DecidableEq X] in
theorem block_positive (hr : R.PosSemidef) (he : Commute R P) (hs : Pᴴ = P) (hp : P * P = P) :
    (P * R).PosSemidef := by
  have h := hr.mul_mul_conjTranspose_same P
  rwa [hs,Matrix.mul_assoc,he.eq,← Matrix.mul_assoc,hp] at h

theorem block_trace (hr : R.PosSemidef) (hl : In L R) (he : Commute R P)
    (hs : Pᴴ = P) (hp : P * P = P) (hx : Fintype.card X ≤ n) :
    trace (P * R) ∈ sums n (insert 0 L) :=
  (in_block hr hl he hp).trace_mem (block_positive hr he hs hp) hx

theorem branch (he : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (ht : Reader.Pass (Reader.controlled E E (fun i j => trace (M i * M j))))
    (hs : ∑ i, M i = R) (i : I) (hn : M i ≠ 0) :
    let P := powerAt (hp i) 0
    Commute R P ∧ M i = (trace (M i) * (trace (P * R))⁻¹) • (P * R) := by
  let P := powerAt (hp i) 0
  have hP := powerAt_support (hp i)
  have hc (j : I) : ∃ c : ℂ, P * M j = c • M i ∧ M j * P = c • M i := by
    have hh := congrArg Matrix.conjTranspose hP.fixed
    rw [Matrix.conjTranspose_mul,hP.hermitian,(hp i).isHermitian.eq] at hh
    by_cases hz : trace (M i * M j) = 0
    · have hf := hP.kernel _ (disjoint_positive (hp i) (hp j) hz)
      have hg := congrArg Matrix.conjTranspose hf
      rw [Matrix.conjTranspose_mul,hP.hermitian,(hp j).isHermitian.eq,Matrix.conjTranspose_zero] at hg
      exact ⟨0,by rw [zero_smul]; exact hf,by rw [zero_smul]; exact hg⟩
    obtain ⟨c,_,eq⟩ := projective_gram he hp ht hz
    exact ⟨c,by rw [eq,Matrix.mul_smul]; exact congrArg (c • ·) hP.fixed,
      by rw [eq,Matrix.smul_mul]; exact congrArg (c • ·) hh⟩
  choose c h1 h2 using hc
  have hq : P * R = (∑ j, c j) • M i := by rw [← hs,Matrix.mul_sum,Finset.sum_smul]; simp only [h1]
  have ht' : R * P = (∑ j, c j) • M i := by rw [← hs,Matrix.sum_mul,Finset.sum_smul]; simp only [h2]
  have hv : 0 < trace (P * R) := by
    rw [← hs,Matrix.mul_sum,Matrix.trace_sum]
    refine Finset.sum_pos' (fun j _ => expectation_nonneg (powerAt_pos _ _) (hp j))
      ⟨i,Finset.mem_univ _,?_⟩
    change 0 < trace (powerAt (hp i) 0 * M i)
    rw [hP.fixed]
    exact lt_of_le_of_ne (hp i).trace_nonneg (Ne.symm (mt (hp i).trace_eq_zero_iff.mp hn))
  refine ⟨ht'.trans hq.symm,?_⟩
  change M i = (trace (M i) * (trace (P * R))⁻¹) • (P * R)
  conv_rhs => rhs; rw [hq]
  have hh := congrArg trace hq
  rw [Matrix.trace_smul,smul_eq_mul] at hh
  rw [smul_smul,mul_right_comm,mul_comm (trace _),← hh,mul_inv_cancel₀ hv.ne',one_smul]

def branchList (n : ℕ) (L K : Set ℂ) :=
  Set.image2 (· * ·) (Set.image2 (· * ·) K (multipliers n L)) (insert 0 L)

theorem branch_finite (hl : L.Finite) (hk : K.Finite) (n : ℕ) : (branchList n L K).Finite :=
  Set.Finite.image2 _ (Set.Finite.image2 _ hk (multipliers_finite hl n)) (hl.insert _)

theorem branch_in (he : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (ht : Reader.Pass (Reader.controlled E E (fun i j => trace (M i * M j))))
    (hs : ∑ i, M i = R) (hr : R.PosSemidef) (hl : In L R) (hx : Fintype.card X ≤ n)
    (i : I) (hm : trace (M i) ∈ K) : In (branchList n L K) (M i) := by
  by_cases hn : M i = 0
  · rw [hn]
    intro z hz h
    rw [spectrum.mem_iff,sub_zero] at hz
    exact False.elim (hz ((isUnit_iff_ne_zero.mpr h).map _))
  obtain ⟨hc,hq⟩ := branch he hp ht hs i hn
  have h1 : powerAt (hp i) 0 * powerAt (hp i) 0 = powerAt (hp i) 0 := by rw [powerAt_mul,zero_add]
  have h2 := (powerAt_support (hp i)).hermitian
  rw [hq]
  exact (in_block hr hl hc h1).scaled (block_positive hr hc h2 h1)
    (Set.mem_image2_of_mem hm ⟨_,block_trace hr hl hc h2 h1 hx,rfl⟩)

end Mass

end Holant.Pauli

