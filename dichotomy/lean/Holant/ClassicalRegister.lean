import Holant.ClassicalIndependence
import Holant.ChannelPowers

/-!
# The matrix register as a support power

Vectorize the filtered contractions of the three-part density. The
support power of their Gram matrix has precisely the communicating
range, including when the contraction map has a kernel. Scalar
normalization leaves this range unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

theorem power_range [DecidableEq U] {M : Op U} (h : M.PosSemidef) :
    LinearMap.range (powerAt h 0).mulVecLin = LinearMap.range M.mulVecLin := by
  apply le_antisymm
  · have he : powerAt h 0 = M * powerAt h (-1) := by
      calc
        _ = powerAt h 1 * powerAt h (-1) := by rw [powerAt_mul,add_neg_cancel]
        _ = _ := by rw [powerAt_one]
    rw [he,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [← (powerAt_support h).fixed]
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

theorem scale_range {M : Op U} {c : ℂ} (hc : c ≠ 0) :
    LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨c • v,by rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.smul_mulVec,Matrix.mulVec_smul]⟩
  · rintro ⟨v,rfl⟩
    exact ⟨c⁻¹ • v,by rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.smul_mulVec,Matrix.mulVec_smul,smul_inv_smul₀ hc]⟩

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def sliceOperator (R : Op ((X × Y) × Z)) (F : Op (X × Y)) :
    (Z × Z → ℂ) →ₗ[ℂ] ((X × X) × (Y × Y) → ℂ) where
  toFun w := vector (F⁻¹ * contraction R (flatten.symm w) * F⁻¹)
  map_add' u v := by
    have h (A B : Op Z) : contraction R (A+B) = contraction R A + contraction R B := by
      ext; simp [contraction,mul_add,Finset.sum_add_distrib]
    rw [map_add,h,Matrix.mul_add,Matrix.add_mul]
    rfl
  map_smul' c u := by
    have h (A : Op Z) : contraction R (c • A) = c • contraction R A := by
      ext; simp [contraction,Finset.mul_sum,mul_left_comm]
    rw [map_smul,h,Matrix.mul_smul,Matrix.smul_mul]
    rfl

variable (R : Op ((X × Y) × Z)) (H : Op X) (G : Op Y)

def columns := LinearMap.toMatrix' (sliceOperator R (H ⊗ₖ G))

def positive := columns R H G * (columns R H G)ᴴ

theorem positive_psd : (positive R H G).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

def register := powerAt (positive_psd R H G) 0

theorem register_hull : pack (register R H G) ∈ Interpolation.hull (positivePowers (positive R H G)) :=
  powerAt_hull _ _

theorem register_range :
    LinearMap.range (register R H G).mulVecLin = LinearMap.range (sliceOperator R (H ⊗ₖ G)) := by
  rw [register,power_range,positive,gram_image,columns]
  have he : ∀ (A : (Z × Z → ℂ) →ₗ[ℂ] ((X × X) × (Y × Y) → ℂ)),
      (LinearMap.toMatrix' A).mulVecLin = A :=
    fun A => LinearMap.ext fun _ => LinearMap.toMatrix'_mulVec _ _
  rw [he]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem vector_injective : Function.Injective (vector (X := X) (Y := Y)) := by
  intro A B h
  ext ⟨x,y⟩ ⟨x',y'⟩
  exact congrFun h ((x,x'),y,y')

theorem unit_filter (hH : IsUnit H) (hG : IsUnit G) : IsUnit (H ⊗ₖ G) := by
  apply isUnit_iff_exists_inv.mpr
  obtain ⟨U,hu⟩ := isUnit_iff_exists_inv.mp hH
  obtain ⟨V,hv⟩ := isUnit_iff_exists_inv.mp hG
  exact ⟨U ⊗ₖ V,by rw [← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]⟩

theorem register_communicates (hH : IsUnit H) (hG : IsUnit G) {c : ℂ} (hc : c ≠ 0) :
    Communicates R H G (c • register R H G) := by
  intro A
  rw [scale_range hc,register_range]
  let F := H ⊗ₖ G
  have hF := F.isUnit_iff_isUnit_det.mp (unit_filter H G hH hG)
  have h1 : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  have h2 : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul _ hF
  constructor
  · rintro ⟨z,hz⟩
    have he : F⁻¹ * contraction R (flatten.symm z) * F⁻¹ = A := vector_injective hz
    refine ⟨flatten.symm z,?_⟩
    change F * A * F = _
    rw [← he,← Matrix.mul_assoc F,← Matrix.mul_assoc F,h1,Matrix.one_mul,
      Matrix.mul_assoc,h2,Matrix.mul_one]
  · rintro ⟨B,hB⟩
    refine ⟨flatten B,?_⟩
    change vector (F⁻¹ * contraction R (flatten.symm (flatten B)) * F⁻¹) = _
    rw [LinearEquiv.symm_apply_apply,← hB]
    change vector (F⁻¹ * (F * A * F) * F⁻¹) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h2,Matrix.one_mul,Matrix.mul_assoc,h1,Matrix.mul_one]

variable [Nonempty X] [Nonempty Y]

theorem register_live (hH : IsUnit H) (hG : IsUnit G)
    (hl : left R = (H*H) ⊗ₖ (G*G)) : register R H G ≠ 0 := by
  have he := contains_identity (register_communicates R H G hH hG one_ne_zero) hl
  obtain ⟨w,hw⟩ := he
  intro hz
  rw [hz,smul_zero,Matrix.mulVecLin_apply,Matrix.zero_mulVec] at hw
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h := congrFun hw ((x,x),y,y)
  change (0 : ℂ) = (1 : Op X) x x * (1 : Op Y) y y at h
  simp at h

variable {A : Op X} {B : Op Y} {D : Op Z}

/-- The only positive test at this step is on the nonzero support power
of the explicit matrix of filtered contractions. -/
theorem obtain_split (ha : A.PosDef) (hb : B.PosDef) (ht : trace B = 1)
    (hl : left R = A ⊗ₖ B) (hi : skip R = A ⊗ₖ D)
    (hr : Function.Surjective (contraction (reassociate R)))
    (test : ∀ P : Op ((X × X) × (Y × Y)),
      pack P ∈ Interpolation.hull (positivePowers (positive R (root A) (root B))) →
      P.PosSemidef → P ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ Matched (c • P)) :
    ∃ (N : Blocks (X × X) (Y × Y)) (_ : Zero (Fin N.n))
      (Q : Splitting X (Fin N.n)), ∀ i, Q.proj i = matrixProject (MatchedSpace.block N i) := by
  have hH := (root_pd ha).isUnit
  have hG := (root_pd hb).isUnit
  have he : left R = (root A * root A) ⊗ₖ (root B * root B) := by
    rw [root_sq ha.posSemidef,root_sq hb.posSemidef,hl]
  obtain ⟨c,hc,hm⟩ := test _ (register_hull R _ _) (powerAt_pos _ _)
    (register_live R _ _ hH hG he)
  obtain ⟨N,z,_,Q,hq⟩ := splitting (register_communicates R _ _ hH hG hc) hm hH hG
    (by rw [root_sq hb.posSemidef,ht]) he
    (D := D) (by rw [root_sq ha.posSemidef,hi]) hr
  exact ⟨N,z,Q,hq⟩

end Change

end Holant.Pauli

