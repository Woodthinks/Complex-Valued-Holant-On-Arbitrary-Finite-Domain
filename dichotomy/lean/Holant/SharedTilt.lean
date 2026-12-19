import Holant.SharedJoint

/-! A generic exponential tilt separates the joint spectrum. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Module Gauge Corners Mixing Interpolation
open scoped MatrixOrder ComplexOrder Classical
variable {ι X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem separated (p q : X → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ i j, p i * Real.exp (t * q i) = p j * Real.exp (t * q j) →
      q i = q j := by
  let bad (z : X × X) := (Real.log (p z.2) - Real.log (p z.1)) / (q z.1 - q z.2)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (insert 0 (Finset.univ.image bad))
  refine ⟨t,fun h => ht (by simp [h]),fun i j e => ?_⟩
  by_contra h
  apply ht
  apply Finset.mem_insert_of_mem
  refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  have hl := congrArg Real.log e
  rw [Real.log_mul (hp i).ne' (Real.exp_pos _).ne',
      Real.log_mul (hp j).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at hl
  dsimp
  linarith

theorem tilt_mem {S : Set (Op X)} (h1 : 1 ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    {U : Rot X} {q : X → ℝ} (hv : realRotate U q ∈ tangent S) (t : ℝ) :
    tab (realRotate U (fun i => Real.exp (t*q i))) ∈ cone (tab '' S) := by
  apply diagonal_from_tangent h1 hm hv
  intro n x y he
  simp only [← Complex.ofReal_sum,Complex.ofReal_inj] at he
  simp only [← Complex.ofReal_prod,← Real.exp_sum,← Finset.mul_sum,he]

theorem tangent_one {S : Set (Op X)} (h1 : 1 ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) : (1 : Op X) ∈ tangent S := by
  rw [← rotateDiagonal_one (1 : Rot X)]
  apply tangent_from_diagonal (p := 1) h1 hm
  · rw [rotateDiagonal_one]
    exact subset_cone _ ⟨_,h1,rfl⟩
  intro n x y _
  simp

end Holant.Channel
