import Holant.MatchedSpectral
import Holant.ChannelLog

/-!
# Spectral substitution on occupied and ambient frames

The first frame may be complete and the second partial. A function
vanishing at zero can be applied on a partial frame. In particular
this removes the dependence of the supported logarithm on eigenbases.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y I : Type} [Fintype X] [Fintype Y]

namespace Frame
variable {J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : Frame X I) (G : Frame Y J) (a : I → ℂ) (b : J → ℂ) (T : Matrix X Y ℂ)

theorem support [DecidableEq X] (ha : ∀ i, a i ≠ 0) :
    SupportOf (F.diagonal a) (F.diagonal 1) := by
  refine ⟨?_,?_,?_⟩
  · exact (F.diagonal_nonneg 1 (fun _ => zero_le_one)).posSemidef.isHermitian.eq
  · rw [F.diagonal_product]
    simp
  intro B hB
  have e : F.diagonal (fun i => (a i)⁻¹) * F.diagonal a = F.diagonal 1 := by
    rw [F.diagonal_product]
    exact congrArg F.diagonal (funext fun i => inv_mul_cancel₀ (ha i))
  rw [← e,Matrix.mul_assoc,hB,mul_zero]

theorem isolated (h : F.diagonal a * T = T * G.diagonal b) (i : I) (j : J)
    (hne : a i ≠ b j) : F.unit i i * T * G.unit j j = 0 := by
  have e := congrArg (fun U => F.unit i i * U * G.unit j j) h
  rw [← Matrix.mul_assoc,F.mul_diagonal,Matrix.smul_mul,Matrix.smul_mul,
    ← Matrix.mul_assoc (F.unit i i) T,Matrix.mul_assoc (F.unit i i * T),
    G.diagonal_mul,Matrix.mul_smul] at e
  exact (smul_eq_zero.mp ((sub_smul _ _ _).trans (sub_eq_zero.mpr e))).resolve_left
    (sub_ne_zero.mpr hne)

theorem block (h : F.diagonal a * T = T * G.diagonal b) (ψ : ℂ → ℂ)
    (h0 : ψ 0 = 0) (i : I) :
    F.unit i i * T * G.diagonal (ψ ∘ b) = ψ (a i) • (F.unit i i * T) := by
  have e : F.unit i i * T * G.diagonal (ψ ∘ b) =
      (ψ (a i) / a i) • (F.unit i i * T * G.diagonal b) := by
    simp only [diagonal,Matrix.mul_sum,Matrix.mul_smul,Finset.smul_sum,smul_smul]
    refine sum_congr rfl fun j _ => ?_
    by_cases hn : a i = b j
    · simp only [Function.comp_apply,← hn]
      by_cases hx : a i = 0
      · simp [hx,h0]
      rw [div_mul_cancel₀ _ hx]
    rw [F.isolated G a b T h i j hn,smul_zero,smul_zero]
  rw [e,Matrix.mul_assoc,← h,← Matrix.mul_assoc,F.mul_diagonal,Matrix.smul_mul,smul_smul]
  by_cases hx : a i = 0
  · simp [hx,h0]
  rw [div_mul_cancel₀ _ hx]

theorem transform [DecidableEq X] (hf : F.diagonal 1 = 1)
    (h : F.diagonal a * T = T * G.diagonal b) (ψ : ℂ → ℂ) (h0 : ψ 0 = 0) :
    F.diagonal (ψ ∘ a) * T = T * G.diagonal (ψ ∘ b) := by
  have ht : (∑ i, F.unit i i) * T = T := by
    rw [show ∑ i, F.unit i i = F.diagonal 1 by simp [diagonal],hf,Matrix.one_mul]
  conv_rhs => lhs; rw [← ht]
  rw [Matrix.sum_mul,Matrix.sum_mul,diagonal,Matrix.sum_mul]
  exact sum_congr rfl fun i _ =>
    (Matrix.smul_mul _ _ _).trans (F.block G a b T h ψ h0 i).symm

end Frame
end Holant.Channel
