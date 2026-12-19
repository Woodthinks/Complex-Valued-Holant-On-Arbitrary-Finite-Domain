import Holant.MachineWeylLine
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Integral matrix representatives from line projections

A line idempotent records all entrywise products of an operator with
its inverse, divided by the dimension. For an operator conjugate to
an integral matrix, the largest entry in the conjugating matrix then
bounds every entry of the operator itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Finset
variable {D G : Type} [Fintype D] [Fintype G] (O : ValuationSubring ℂ)

theorem bounded {T : Matrix D D ℂ} {U : Matrix D G ℂ} {H : Matrix G G ℂ}
    {c : ℂ} (nz : U ≠ 0) (ht : ∀ i j, T i j ∈ O) (hh : ∀ i j, H i j ∈ O)
    (e : T * U * H = c • U) : c ∈ O := by
  obtain ⟨i,j,h⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra! hz
    exact nz (Matrix.ext hz)
  obtain ⟨⟨x,y⟩,_,r⟩ := exists_max_image univ (fun p : D × G => O.valuation (U p.1 p.2))
    ⟨(i,j),mem_univ _⟩
  have pos : 0 < O.valuation (U x y) := (pos_of_ne_zero ((map_ne_zero _).mpr h)).trans_le
    (r (i,j) (mem_univ _))
  have v : O.valuation ((T * U * H) x y) ≤ O.valuation (U x y) := by
    simp only [Matrix.mul_apply,Finset.sum_mul]
    refine O.valuation.map_sum_le fun a _ => O.valuation.map_sum_le fun b _ => ?_
    rw [map_mul,map_mul]
    have l : O.valuation (T x b) ≤ 1 := (O.valuation_le_one_iff _).mpr (ht x b)
    have k : O.valuation (H a y) ≤ 1 := (O.valuation_le_one_iff _).mpr (hh a y)
    exact (mul_le_mul_of_nonneg_left k zero_le).trans
      ((mul_one _).trans_le ((mul_le_mul_of_nonneg_right l zero_le).trans
        ((one_mul _).trans_le (r (b,a) (mem_univ _)))))
  rw [e,Matrix.smul_apply,smul_eq_mul,map_mul] at v
  exact (O.valuation_le_one_iff _).mp
    (le_of_mul_le_mul_right (v.trans_eq (one_mul _).symm) pos)

variable [DecidableEq D] [Nonempty D] [DecidableEq G]

omit [DecidableEq G] [Fintype G] in
theorem slice_integral {Q : Matrix (D × D) (D × D) ℂ} {M N : Matrix D D ℂ}
    (hp : Pair Q M N (Fintype.card D : ℂ)⁻¹) (hq : ∀ i j, Q i j ∈ O)
    (i j x y : D) : (M i j • Nᵀ) x y ∈ O := by
  have e : (M i j • Nᵀ) x y = (Fintype.card D : ℂ) * Q (i,j) (y,x) := by
    rw [hp.rep,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne'),one_mul]
    rfl
  rw [e]
  exact mul_mem (natCast_mem O _) (hq _ _)

theorem representative {Q : Matrix (D × D) (D × D) ℂ} {M N : Matrix D D ℂ}
    (hp : Pair Q M N (Fintype.card D : ℂ)⁻¹) (hq : ∀ i j, Q i j ∈ O)
    {U : Matrix D G ℂ} {V : Matrix G D ℂ} {H : Matrix G G ℂ}
    (uv : U * V = 1) (vu : V * U = 1) (hh : ∀ i j, H i j ∈ O)
    (he : Q *ᵥ flat (U * H * V) = flat (U * H * V)) (i j : D) :
    (U * H * V) i j ∈ O := by
  obtain ⟨c,hc⟩ := hp.image he
  have n : U ≠ 0 := fun h => zero_ne_one (by rwa [h,Matrix.zero_mul] at uv)
  have nm : Nᵀ * M = 1 := by
    rw [← Matrix.transpose_transpose M,← Matrix.transpose_mul,hp.inverse,Matrix.transpose_one]
  refine bounded O n (slice_integral O hp hq i j) hh ?_
  have w : U * H = (c • M) * U := by rw [← hc,Matrix.mul_assoc,vu,Matrix.mul_one]
  rw [hc,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ U,w,
    ← Matrix.mul_assoc Nᵀ,Matrix.mul_smul,nm,Matrix.smul_mul,Matrix.one_mul,smul_smul,
    Matrix.smul_apply,smul_eq_mul,mul_comm c]

end Holant.Oracle.Chart.Weyl
