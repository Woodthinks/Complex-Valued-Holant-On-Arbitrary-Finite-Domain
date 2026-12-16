import Holant.Cone
import Holant.GramInverse

/-! Recovery of an arbitrary linear functional on powers from dependent
samples. The algorithm only requires scalar products on the base space.
No coordinate indexed by a word of length r is formed. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Interpolation

open Matrix Leverrier
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def design (r : ℕ) (w : J → I → ℂ) : Matrix (Fin r → I) J ℂ :=
  Matrix.of fun x j => power r (w j) x

def moments (r : ℕ) (w : J → I → ℂ) (v : I → ℂ) :=
  fun j => (∑ i, star (w j i) * v i)^r

def gram (r : ℕ) (w : J → I → ℂ) : Matrix J J ℂ :=
  Matrix.of fun i j => moments r w (w j) i

omit [Fintype J] [DecidableEq J] in
theorem moments_formula (r : ℕ) (w : J → I → ℂ) (v : I → ℂ) :
    (design r w)ᴴ *ᵥ power r v = moments r w v := by
  ext j
  have he : (∏ _ : Fin r, ∑ i, star (w j i) * v i) = (∑ i, star (w j i) * v i)^r := by simp
  rw [moments,← he,Fintype.prod_sum]
  simp only [mulVec,dotProduct,conjTranspose_apply,design,Matrix.of_apply,
    power,Finset.prod_mul_distrib,star_prod]

omit [Fintype J] [DecidableEq J] in
theorem gram_formula (r : ℕ) (w : J → I → ℂ) :
    (design r w)ᴴ * design r w = gram r w := by
  ext i j
  exact congrFun (moments_formula r w (w j)) i

omit [Fintype I] [DecidableEq J] in
theorem design_action (r : ℕ) (w : J → I → ℂ) (c : J → ℂ) :
    design r w *ᵥ c = ∑ i, c i • power r (w i) := by
  ext x
  simp [mulVec,dotProduct,design,Finset.sum_apply,mul_comm]

theorem functional_recovery (r : ℕ) (w : J → I → ℂ) (v : I → ℂ)
    (L : Module.Dual ℂ ((Fin r → I) → ℂ))
    (hs : ∃ c : J → ℂ, ∑ i, c i • power r (w i) = power r v) {b : ℂ} (hb : b ≠ 0) :
    ∑ i, ((b • solve (b • gram r w)) *ᵥ moments r w v) i * L (power r (w i)) =
      L (power r v) := by
  obtain ⟨c,hc⟩ := hs
  let W := design r w
  have hw : W *ᵥ c = power r v := (design_action r w c).trans hc
  have h : W *ᵥ ((b • solve (b • gram r w)) *ᵥ moments r w v) = power r v := by
    rw [← moments_formula,← gram_formula,← hw]
    simp only [W,Matrix.mulVec_mulVec,← Matrix.mul_assoc,gram_retraction _ hb]
  rw [show W = design r w from rfl,design_action] at h
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L h

end Holant.Interpolation
