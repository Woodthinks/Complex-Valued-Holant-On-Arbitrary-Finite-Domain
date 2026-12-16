import Holant.ChannelContrast

/-!
# Simultaneous spectral interpolation without choosing eigenvectors

A family of orthogonal projections summing to the identity suffices.
In each synchronized degree its products resolve the identity again.
Interpolation on the finite set of eigenvalue sums then determines all
prescribed products that respect collisions.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [Fintype X] [DecidableEq X]

structure Resolution (P : I → Op X) : Prop where
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  sum : ∑ i, P i = 1

def spectral (P : I → Op X) (f : I → ℂ) := ∑ i, f i • P i

variable {P : I → Op X}

theorem Resolution.act (h : Resolution P) (f : I → ℂ) (i : I) :
    spectral P f * P i = f i • P i := by
  rw [spectral,Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.smul_mul,h.idem]
  · intro j _ hji
    rw [Matrix.smul_mul,h.orth _ _ hji,smul_zero]

theorem Resolution.square (h : Resolution P) :
    Resolution (fun p : I × I => P p.1 ⊗ₖ P p.2) := by
  constructor
  · intro i
    rw [← Matrix.mul_kronecker_mul,h.idem,h.idem]
  · rintro ⟨i,j⟩ ⟨k,l⟩ hn
    rw [← Matrix.mul_kronecker_mul]
    by_cases he : i = k
    · have hne : j ≠ l := fun hj => hn (Prod.ext he hj)
      rw [h.orth _ _ hne,Matrix.kronecker_zero]
    · rw [h.orth _ _ he,Matrix.zero_kronecker]
  · rw [Fintype.sum_prod_type]
    simp only [← pair_sum,← sum_pair,h.sum,Matrix.one_kronecker_one]

omit [Fintype X] [DecidableEq X] in
theorem graph_spectral (P : I → Op X) (W : Matrix I I ℝ) :
    graphArray P W = spectral (fun p : I × I => P p.1 ⊗ₖ P p.2) (fun p => W p.1 p.2) := by
  rw [spectral,Fintype.sum_prod_type]
  rfl

def sectorPower (P : I → Op X) {n : ℕ} (r : Fin n → I) := mixed (fun k => P (r k))

theorem Resolution.sector_sum (h : Resolution P) (n : ℕ) :
    (∑ r : Fin n → I, sectorPower P r) = 1 := by
  rw [← tensor_one,← h.sum]
  ext x y
  simp only [tensor,sectorPower,mixed,Matrix.of_apply,Matrix.sum_apply,Fintype.prod_sum]

theorem Resolution.sector_tensor (h : Resolution P) {n : ℕ} (f : I → ℂ) (r : Fin n → I) :
    tensor n (spectral P f) * sectorPower P r =
      (∏ i, f (r i)) • sectorPower P r := by
  change mixed (fun _ => spectral P f) * mixed (fun k => P (r k)) = _
  rw [mixed_mul]
  ext x y
  simp only [sectorPower,mixed,Matrix.of_apply,h.act,Matrix.smul_apply,smul_eq_mul,
    Finset.prod_mul_distrib]

theorem Resolution.sector_slot (h : Resolution P) {n : ℕ} (i : Fin n)
    (f : I → ℂ) (r : Fin n → I) :
    slot i (spectral P f) * sectorPower P r = f (r i) • sectorPower P r := by
  rw [slot,sectorPower,mixed_mul]
  ext x y
  simp only [mixed,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => P (r k) (x k) (y k)) (Finset.mem_univ i)]
  simp only [↓reduceIte,h.act,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_))
  simp only [(Finset.mem_erase.mp hj).1,↓reduceIte,Matrix.one_mul]

theorem Resolution.sector_insertion (h : Resolution P) {n : ℕ}
    (f : I → ℂ) (r : Fin n → I) :
    insertion n (spectral P f) * sectorPower P r =
      (∑ i, f (r i)) • sectorPower P r := by
  simp only [insertion_def,Matrix.sum_mul,h.sector_slot,Finset.sum_smul]

end Holant.Channel.Mixing