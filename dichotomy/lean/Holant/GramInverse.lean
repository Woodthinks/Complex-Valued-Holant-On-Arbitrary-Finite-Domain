import Holant.Leverrier

/-! A pivot-independent reconstruction formula for dependent samples. The
only inversions used are scalar, with the convention that zero maps to
zero. The scaling parameter will clear all the Gram matrix denominators. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Leverrier
open scoped ComplexOrder MatrixOrder
open Matrix Holant.Gauge Holant.Channel.Corners

variable {I J : Type} [Fintype I] [DecidableEq I]

open Classical in
def mask (M : Matrix I I ℂ) (k : ℕ) : ℂ :=
  ∏ i : Fin (Fintype.card I), if k < i.val ∧ pivot M i.val ≠ 0 then 0 else 1

def weight (M : Matrix I I ℂ) (k : ℕ) :=
  mask M k * (((k+1 : ℕ) : ℂ) / pivot M k)

def solve (M : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k : Fin (Fintype.card I), weight M k.val • stage M k.val

variable (U : Rot I) (x : I → ℂ)

theorem mask_last {k : ℕ} (hk : k+1 = (live x).card) :
    mask (rotateDiagonal U x) k = 1 := by
  classical
  apply Finset.prod_eq_one
  intro i _
  exact ite_eq_right (fun h => h.2 (past_pivot U x (hk ▸ (show k+1 ≤ i.val from h.1))))

theorem weight_early {k j : ℕ} (hk : k+1 = (live x).card) (hj : j < k) :
    weight (rotateDiagonal U x) j = 0 := by
  classical
  have h : k < Fintype.card I := by
    have hc : (live x).card ≤ Fintype.card I := Finset.card_le_univ _
    omega
  have hz : mask (rotateDiagonal U x) j = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨k,h⟩ : Fin (Fintype.card I)))
    exact ite_eq_left ⟨hj,last_pivot U x hk⟩
  rw [weight,hz,zero_mul]

theorem solve_formula {k : ℕ} (hk : k+1 = (live x).card) :
    solve (rotateDiagonal U x) =
      (((k+1 : ℕ) : ℂ) / pivot (rotateDiagonal U x) k) • stage (rotateDiagonal U x) k := by
  have h : k < Fintype.card I := by
    have hc : (live x).card ≤ Fintype.card I := Finset.card_le_univ _
    omega
  unfold solve
  rw [Finset.sum_eq_single (⟨k,h⟩ : Fin (Fintype.card I))]
  · simp only [weight,mask_last U x hk,one_mul]
  · intro j _ hj
    have hne : j.val ≠ k := fun e => hj (Fin.ext e)
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · rw [weight_early U x hk hlt,zero_smul]
    · rw [weight,past_pivot U x (by omega),div_zero,mul_zero,zero_smul]
  · exact fun he => (he (Finset.mem_univ _)).elim

theorem solve_identity :
    let A := rotateDiagonal U x
    A * solve A * A = A := by
  dsimp only
  cases hk : (live x).card with
  | zero =>
    have hx : x = 0 := by
      ext i
      by_contra h
      have hm : i ∈ live x := Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i,hm⟩)) hk
    rw [hx,rotateDiagonal_zero,Matrix.zero_mul,Matrix.zero_mul]
  | succ k =>
    let M := rotateDiagonal U x
    have hn : pivot M k ≠ 0 := last_pivot _ _ hk.symm
    have ha : stage M (k+1) * M = 0 := hk ▸ stage_annihilates U x
    rw [stage,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
      sub_eq_zero] at ha
    rw [solve_formula U x hk.symm,Matrix.mul_smul,Matrix.smul_mul,div_eq_inv_mul,
      mul_smul,← ha]
    exact inv_smul_smul₀ hn _

variable [Fintype J]

theorem scaled_gram (W : Matrix J I ℂ) (b : ℂ) :
    let M := b • (Wᴴ * W)
    M * solve M * M = M := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian
  let U := h.eigenvectorUnitary
  let x : I → ℂ := fun i => h.eigenvalues i
  have he : Wᴴ * W = rotateDiagonal U x := h.spectral_theorem
  dsimp only
  rw [he,← rotateDiagonal_smul]
  exact solve_identity _ _

theorem gram_retraction (W : Matrix J I ℂ) {b : ℂ} (hb : b ≠ 0) :
    W * (b • solve (b • (Wᴴ * W))) * Wᴴ * W = W := by
  let A := Wᴴ * W
  let S := b • solve (b • A)
  have h : A * S * A = A := by
    apply (smul_right_injective _ hb)
    have e : b • A * solve (b • A) * (b • A) = b • A := scaled_gram W b
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul] at e
    unfold S
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact e
  let Y := S * A - 1
  have he : A * Y = 0 := by
    unfold Y
    rw [Matrix.mul_sub,← Matrix.mul_assoc,h,Matrix.mul_one,sub_self]
  have h0 : W * Y = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    unfold A at he
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,he,Matrix.mul_zero]
  change W * S * Wᴴ * W = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  unfold Y at h0
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h0
  exact h0

end Holant.Leverrier
