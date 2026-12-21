import Framework.Port
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Complex matrix rank of the two-ended observation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.PortQuotient
open Matrix Module

theorem rank_blocks {U W S : Type} [Fintype W] [Fintype S] [DecidableEq S]
    {a : U → S} {b : W → S} (ha : Function.Surjective a) (hb : Function.Surjective b)
    (M : Matrix U W ℂ) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ i j, M i j = if a i = b j then c else 0) :
    M.rank = Fintype.card S := by
  let P : Matrix U S ℂ := Matrix.of fun i k => if a i=k then c else 0
  let Q : Matrix S W ℂ := Matrix.of fun k j => if k=b j then 1 else 0
  have e : M=P*Q := by
    ext i j
    simp [h,P,Q,Matrix.mul_apply]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · let N := M.submatrix (Function.surjInv ha) (Function.surjInv hb)
    have ne : N = c • (1 : Matrix S S ℂ) := by
      ext i j
      simp [N,h,Function.surjInv_eq,Matrix.one_apply]
    have hl : (c⁻¹ • (1 : Matrix S S ℂ)) * N = 1 := by
      rw [ne,Matrix.smul_mul,Matrix.one_mul,inv_smul_smul₀ hc]
    have h' := Matrix.rank_mul_le_right (c⁻¹ • (1 : Matrix S S ℂ)) N
    rw [hl,Matrix.rank_one] at h'
    exact h'.trans (Matrix.rank_submatrix_le _ _ _)

variable {K D U W : Type} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [Fintype K] [Fintype D] [Fintype W] [FiniteDimensional K D]

def incidence (P : D →ₗ[K] U) (Q : D →ₗ[K] W) : Matrix U W ℂ :=
  Matrix.of fun u w => (Nat.card {x // P x=u ∧ Q x=w} : ℂ)

theorem rank (P : D →ₗ[K] U) (Q : D →ₗ[K] W)
    (hp : Function.Surjective P) (hq : Function.Surjective Q) :
    (incidence P Q).rank = Fintype.card K ^ finrank K (H P Q) := by
  classical
  let _ := Fintype.ofFinite (Common P Q)
  have hf : Function.Surjective (first P Q hp) := by
    intro q
    obtain ⟨x,rfl⟩ := (joint P Q).mkQ_surjective q
    exact ⟨P x,first_apply P Q hp x⟩
  have hg : Function.Surjective (second P Q hq) := by
    intro q
    obtain ⟨x,rfl⟩ := (joint P Q).mkQ_surjective q
    exact ⟨Q x,second_apply P Q hq x⟩
  rw [← common_dimension P Q,← Module.card_eq_pow_finrank (K := K)]
  refine rank_blocks hf hg _ (c := ((Fintype.card K ^ (finrank K D + finrank K (H P Q)
    - (finrank K U + finrank K W)) : ℕ) : ℂ)) (Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)) ?_
  intro i j
  simp only [incidence,Matrix.of_apply,count P Q hp hq,Nat.cast_ite,Nat.cast_zero]

end Holant.Framework.PortQuotient
