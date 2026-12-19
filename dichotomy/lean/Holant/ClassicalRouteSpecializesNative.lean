import Holant.ChannelFlagIntegralPaths
import Holant.ClassicalLiftUnit
import Holant.MachineScanPlace

/-! Projective transport reads already provide exact paired lifts.
The two scale factors multiply to a unit whose residue is one. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Channel.Filtration.Link

open Matrix Oracle.Chart.Transfer Pauli.Slot.Toral
open scoped Classical ComplexOrder

variable {X Y K : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Nonempty Y] [Field K] {v : Descent.Place K}

theorem Specializes.native_pair {A : Map ℂ X Y} {B : Map K X Y}
    (h : Specializes v.A.subtype v.reduce A B) {T : Matrix Y X ℂ} (prop : Proportional T)
    (back : A.back = Tᴴ) :
    ∃ s : ℂ, s ≠ 0 ∧ Along v ((normFactor (s • T))⁻¹ • (s • T)) B.val ∧ Along v (s • T)ᴴ B.back := by
  obtain ⟨F,c,hF,hf⟩ := h.val
  obtain ⟨N,d,hN,hn⟩ := h.back
  have h₁ : Along v (c • A.val) B.val := ⟨F,hF,hf⟩
  have h₂ : Along v (d • A.back) B.back := ⟨N,hN,hn⟩
  have factor : Scalar v (c*d) 1 := by
    obtain ⟨Q,hQ,hq⟩ := h₁.mul h₂
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,A.val_back] at hQ
    rw [B.val_back] at hq
    let y : Y := Classical.choice inferInstance
    refine ⟨Q y y,?_,?_⟩
    · change Q.map v.A.subtype y y = _
      rw [hQ,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    · change Q.map v.reduce y y = _
      rw [hq,Matrix.one_apply_eq]
  have cd := factor.source_ne (one_ne_zero : (1 : K) ≠ 0)
  have hc := left_ne_zero_of_mul cd
  have hd := right_ne_zero_of_mul cd
  let s := (star c)⁻¹
  have hs : s ≠ 0 := inv_ne_zero (star_ne_zero.mpr hc)
  have star_s : star s = c⁻¹ := by rw [show s = (star c)⁻¹ from rfl,star_inv₀,star_star]
  have eq_back : (s • T)ᴴ = c⁻¹ • A.back := by rw [Matrix.conjTranspose_smul,star_s,back]
  have gram := (prop.scale hs).factor
  have left : ((normFactor (s • T))⁻¹ • (s • T)) * (s • T)ᴴ = 1 := by
    rw [Matrix.smul_mul,gram.2.1,smul_smul,inv_mul_cancel₀ gram.1.ne',one_smul]
  have right : (s • T)ᴴ * (c • A.val) = 1 := by
    rw [eq_back,Matrix.smul_mul,Matrix.mul_smul,smul_smul,A.back_val,inv_mul_cancel₀ hc,one_smul]
  have eq_forward : (normFactor (s • T))⁻¹ • (s • T) = c • A.val := by
    calc
      _ = ((normFactor (s • T))⁻¹ • (s • T)) * ((s • T)ᴴ * (c • A.val)) := by rw [right,Matrix.mul_one]
      _ = c • A.val := by rw [← Matrix.mul_assoc,left,Matrix.one_mul]
  have h_back := h₂.smul (factor.inv (one_ne_zero : (1 : K) ≠ 0))
  rw [inv_one,one_smul,smul_smul,mul_inv,mul_assoc,inv_mul_cancel₀ hd,mul_one,← eq_back] at h_back
  exact ⟨s,hs,eq_forward.symm ▸ h₁,h_back⟩

theorem Specializes.native_pair_of_scaled_back {A : Map ℂ X Y} {B : Map K X Y}
    (h : Specializes v.A.subtype v.reduce A B) {T : Matrix Y X ℂ} (prop : Proportional T)
    {l : ℂ} (hl : l ≠ 0) (back : A.back = l • Tᴴ) :
    ∃ s : ℂ, s ≠ 0 ∧ Along v ((normFactor (s • T))⁻¹ • (s • T)) B.val ∧ Along v (s • T)ᴴ B.back := by
  have bound : A.back = (star l • T)ᴴ := by rw [Matrix.conjTranspose_smul,star_star,back]
  obtain ⟨s,hs,primal,dual⟩ := h.native_pair (prop.scale (star_ne_zero.mpr hl)) bound
  exact ⟨s * star l,mul_ne_zero hs (star_ne_zero.mpr hl),
    by simpa only [smul_smul] using primal,by simpa only [smul_smul] using dual⟩

end Holant.Channel.Filtration.Link
