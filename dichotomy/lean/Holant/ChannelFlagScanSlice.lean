import Holant.ChannelFlagScanAt

/-!
# Individual block projections from an equality gate

A slice of the gate acts by a scalar on each block projection. A
largest entry in a column proves integrality. A highest filtration
weight in a column proves preservation of the flag after reduction.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Descent

variable {v : Place K} {G : View K X} {H : View K Y} {I : View K Z}
    {A B : Op ℂ X} {C : Op ℂ Y}

variable {J R : Type} [Fintype J] [CommRing R]

def equal (P : J → Op R X) := ∑ j, P j ⊗ₖ P j

def sectionAt (T : Op R (X × X)) (x y : X) : Op R X :=
  Matrix.of fun i j => T (x,i) (y,j)

omit [DecidableEq X] in
theorem section_eq {P : J → Op R X} (hi : ∀ i, P i * P i = P i)
    (ho : ∀ i j, i ≠ j → P i * P j = 0) (x y : X) (j : J) :
    sectionAt (equal P) x y * P j = P j x y • P j := by
  have he : sectionAt (equal P) x y = ∑ i, P i x y • P i := by
    ext a b
    simp only [equal,sectionAt,Matrix.of_apply,Matrix.sum_apply,kronecker_apply,
      Matrix.smul_apply,smul_eq_mul]
  rw [he,Matrix.sum_mul,sum_eq_single_of_mem j (mem_univ j),Matrix.smul_mul,hi]
  exact fun i _ e => by rw [Matrix.smul_mul,ho i j e,smul_zero]

omit [DecidableEq X] in
theorem integral_column (T P : Op ℂ X) (ht : ∀ i j, T i j ∈ v.A)
    (h : P ≠ 0) {z₀ : ℂ} (he : T * P = z₀ • P) : z₀ ∈ v.A := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, P x y ≠ 0 := by
    by_contra! hn
    exact h (Matrix.ext hn)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => v.A.valuation (P i y))
    ⟨x,mem_univ x⟩
  have hx : 0 < v.A.valuation (P x y) := pos_of_ne_zero ((map_ne_zero _).mpr hxy)
  have hn := hx.trans_le (hi _ (mem_univ x))
  have h₁ : v.A.valuation ((T * P) i y) ≤ v.A.valuation (P i y) := by
    rw [Matrix.mul_apply]
    refine v.A.valuation.map_sum_le (fun j hj => ?_)
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right ((v.A.valuation_le_one_iff _).mpr (ht i j)) zero_le).trans
      ((one_mul _).trans_le (hi j hj))
  rw [he,Matrix.smul_apply,smul_eq_mul,map_mul] at h₁
  rw [← v.A.valuation_le_one_iff]
  exact le_of_mul_le_mul_right (h₁.trans_eq (one_mul _).symm) hn

omit [DecidableEq X] in
theorem stable_column (T P : Op K X) (w : X → ℝ) (x y : X)
    (ht : ∀ i j, T i j ≠ 0 → w x + w i ≤ w y + w j)
    (he : T * P = P x y • P) (hn : P x y ≠ 0) : w x ≤ w y := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (univ.filter fun j => P j y ≠ 0) w
    ⟨x,mem_filter.mpr ⟨mem_univ x,hn⟩⟩
  have h₁ : (T*P) i y ≠ 0 := by
    rw [he,Matrix.smul_apply,smul_eq_mul]
    exact mul_ne_zero hn (mem_filter.mp hi).2
  obtain ⟨j,hj,hu⟩ := exists_ne_zero_of_sum_ne_zero h₁
  exact le_of_add_le_add_right ((ht i j (left_ne_zero_of_mul hu)).trans
    (add_le_add_right (hm j (mem_filter.mpr ⟨hj,right_ne_zero_of_mul hu⟩)) _))

theorem stable_equal {P : J → Op K X} (hi : ∀ i, P i * P i = P i)
    (ho : ∀ i j, i ≠ j → P i * P j = 0)
    (h : Stable (G.pair G) (equal P)) (j : J) : Stable G (P j) := by
  let Q := fun j => conj G.g (P j)
  have h₁ : ∀ i, Q i * Q i = Q i := fun i => by
    rw [show Q i = conj G.g (P i) from rfl,← Controlled.conj_mul,hi]
  have h₂ : ∀ i j, i ≠ j → Q i * Q j = 0 := by
    intro i j e
    unfold Q
    rw [← Controlled.conj_mul,ho i j e]
    simp [conj]
  have he : conj (G.pair G).g (equal P) = equal Q := by
    rw [equal,equal,conj,Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun i _ => View.product G G (P i) (P i)
  rw [stable,he] at h
  rw [stable]
  exact fun x y e => stable_column _ _ G.w x y
    (fun a b h₀ => h (x,a) (y,b) h₀) (section_eq h₁ h₂ x y j) e


end ReplayOp
end Holant.Channel.Filtration