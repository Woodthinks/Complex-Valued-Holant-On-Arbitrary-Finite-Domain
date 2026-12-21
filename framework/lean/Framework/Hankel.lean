import Framework.Cuts
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Separating torsion classes without changing the diagram

The leading nonsingular minor is a Vandermonde determinant squared
times the product of the nonzero weights. Repeated eigenvalues are
counted in those weights before taking the rank.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Framework.Spectral
open Matrix

section
variable {n r : ℕ} (z w : Fin r → ℂ)

def moment (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∑ k, z k ^ i.val * w k * z k ^ j.val

theorem moment_rank (le : r ≤ n) (inj : Function.Injective z)
    (nz : ∀ k, w k ≠ 0) : (moment z w n).rank = r := by
  let U : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i k => z k ^ i.val * w k
  let V : Matrix (Fin r) (Fin n) ℂ := Matrix.of fun k i => z k ^ i.val
  have e : moment z w n = U * V := by ext; rfl
  apply Nat.le_antisymm
  · rw [e]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin r).le)
  · let a := Fin.castLE le
    have f : (moment z w n).submatrix a a =
        (vandermonde z)ᵀ * diagonal w * vandermonde z := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.submatrix_apply, moment, Matrix.of_apply, a, Fin.val_castLE,
        Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
    have hu : IsUnit ((moment z w n).submatrix a a) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, f, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, Matrix.det_diagonal]
      have hv := Matrix.det_vandermonde_ne_zero_iff.mpr inj
      exact mul_ne_zero (mul_ne_zero hv (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)) hv
    have h := Matrix.rank_submatrix_le (moment z w n) a a
    rwa [rank_of_isUnit _ hu, Fintype.card_fin] at h

end

section
variable {ι : Type*} [Fintype ι]

open scoped Classical in
def support (x : ι → ℂ) := (Finset.univ.image x).erase 0

theorem mem_support (x : ι → ℂ) (z : ℂ) :
    z ∈ support x ↔ z ≠ 0 ∧ ∃ i, x i = z := by
  classical
  simp [support]

open scoped Classical in
def count (x : ι → ℂ) (z : ℂ) := (Finset.univ.filter fun i => x i = z).card

theorem count_ne {x : ι → ℂ} {z : ℂ} (hz : z ∈ support x) : (count x z : ℂ) ≠ 0 := by
  classical
  obtain ⟨_, i, hi⟩ := (mem_support _ _).mp hz
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi⟩⟩).ne'

theorem moments (x : ι → ℂ) (a b : ℕ) :
    (∑ i, x i ^ (a + b + 1)) =
    ∑ z ∈ support x, z^a * ((count x z : ℂ) * z) * z^b := by
  classical
  let u := Finset.univ.image x
  have e (i : ι) (_ : i ∈ Finset.univ) : x i ∈ u :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to e]
  change _ = ∑ z ∈ u.erase 0, _
  have rem := Finset.sum_subset (Finset.erase_subset (0 : ℂ) u)
      (f := fun z => z^a * ((count x z : ℂ) * z) * z^b) (by
        intro z hz hn
        have eq : z = 0 := Classical.byContradiction fun h => hn (Finset.mem_erase.mpr ⟨h,hz⟩)
        simp [eq])
  rw [rem]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (∑ i ∈ Finset.univ.filter (fun i => x i = z), x i ^ (a + b + 1)) =
      ∑ _i ∈ Finset.univ.filter (fun i => x i = z), z ^ (a + b + 1) :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hz, Finset.sum_const, nsmul_eq_mul, pow_succ, pow_add]
  unfold count
  ring

variable [DecidableEq ι]

def hankel (A : Matrix ι ι ℂ) (m : ℕ) :
    Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
  Matrix.of fun i j => Matrix.trace (A ^ (m * (i.val + j.val + 1)))

/-- Shifted powers remove the zero roots, even for nonsemisimple A. -/
theorem hankel_rank {A : Matrix ι ι ℂ} {x : ι → ℂ}
    (hx : Spectrum.HasTraceSpectrum A x) (m : ℕ) :
    (hankel A m).rank = (support (fun i => x i ^ m)).card := by
  classical
  let y := fun i => x i ^ m
  let s := support y
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let z := fun i => (e i).val
  let w := fun i => (count y (z i) : ℂ) * z i
  have eq : hankel A m = moment z w (Fintype.card ι) := by
    ext i j
    rw [hankel, Matrix.of_apply, hx, moment, Matrix.of_apply]
    simp only [pow_mul]
    rw [moments y, Finset.sum_subtype s (fun a => Iff.rfl)]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [eq]
  have le : s.card ≤ Fintype.card ι := by
    unfold s support
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (Finset.card_image_le.trans (Finset.card_univ.le))
  exact moment_rank z w le (fun _ _ eq => e.injective (Subtype.ext eq)) fun i =>
    mul_ne_zero (count_ne (e i).property) ((mem_support _ _).mp (e i).property).1


/-- The exponent identifies exactly the equivalence classes modulo roots
of unity. Thus the rank works on a single matrix, even when powering is
incompatible with another condition on the chosen diagram. -/
theorem hankel_le_one_iff (K : Type*) [Field K] [CharZero K] [Algebra K ℂ]
    [FiniteDimensional ℚ K] (A : Matrix ι ι K) :
    (hankel (A.map (algebraMap K ℂ)) (Orders.exponent K (Fintype.card ι))).rank ≤ 1 ↔
      Periodic (A.map (algebraMap K ℂ)) := by
  classical
  let m := Orders.exponent K (Fintype.card ι)
  have hm : 0 < m := Orders.exponent_pos _
  obtain ⟨x, hx, roots⟩ := Spectrum.exists_traceSpectrum (A.map (algebraMap K ℂ))
  have mem (i) : x i ∈ (A.map (algebraMap K ℂ)).charpoly.roots := by
    rw [roots, Multiset.mem_map]
    exact ⟨i, Finset.mem_univ _, rfl⟩
  rw [hankel_rank hx, Finset.card_le_one]
  constructor
  · intro h a ha b hb na nb
    rw [roots, Multiset.mem_map] at ha hb
    obtain ⟨i, _, rfl⟩ := ha
    obtain ⟨j, _, rfl⟩ := hb
    have e : x i ^ m = x j ^ m :=
      h _ ((mem_support _ _).mpr ⟨pow_ne_zero _ na, i, rfl⟩)
        _ ((mem_support _ _).mpr ⟨pow_ne_zero _ nb, j, rfl⟩)
    exact ⟨m, hm, by rw [div_pow, e, div_self (pow_ne_zero _ nb)]⟩
  · intro per a ha b hb
    obtain ⟨na, i, rfl⟩ := (mem_support _ _).mp ha
    obtain ⟨nb, j, rfl⟩ := (mem_support _ _).mp hb
    have ni : x i ≠ 0 := fun hz => na (by change x i ^ m = 0; rw [hz, zero_pow hm.ne'])
    have nj : x j ≠ 0 := fun hz => nb (by change x j ^ m = 0; rw [hz, zero_pow hm.ne'])
    have e := Orders.root_ratio_pow A (mem i) (mem j) (per _ (mem i) _ (mem j) ni nj)
    rw [div_pow] at e
    exact (div_eq_one_iff_eq (pow_ne_zero _ nj)).mp e

/-- Simultaneous tests may use any additional predicate on the same diagram. -/
theorem joint_test {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {F : Alphabet D} (G : Cut.Open F I) (P : Cut.Open F I → Prop) :
    (P G ∧ ¬Periodic (Cut.transfer G)) ↔
    P G ∧ 2 ≤ (hankel (Cut.transfer G) (Cut.exponent F I)).rank := by
  obtain ⟨A, ha⟩ := Cut.from_field G
  rw [← ha, ← hankel_le_one_iff (Coordinates.subfield F), not_le]
  rfl

end

end Holant.Framework.Spectral
