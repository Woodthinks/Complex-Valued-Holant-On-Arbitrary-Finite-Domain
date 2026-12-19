import Holant.ChannelFlagRectangle
import Holant.ClassicalGrid

/-!
# Positive sandwich tests on a product subspace
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
theorem gram_lift (W : Op X) (hd : D.PosDef) {J : Matrix X Y ℂ}
    (h : ∃ T, W * T = J) : ∃ T, expand W D * T = J := by
  obtain ⟨T,rfl⟩ := h
  have he : expand W D = W * root D * (W * root D)ᴴ := by
    rw [Matrix.conjTranspose_mul,root_star,← Matrix.mul_assoc,Matrix.mul_assoc W,
      root_sq hd.posSemidef,expand]
  let V := (root D)⁻¹ * T
  have hV : W * T = (W * root D) * V := by
    rw [Matrix.mul_assoc]
    unfold V
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (root_det hd)]
  rw [hV,he]
  have hv (j : Y) : (W * root D) *ᵥ (fun i => V i j) ∈
      LinearMap.range (W * root D * (W * root D)ᴴ).mulVecLin := by
    rw [gram_image]
    exact ⟨_,rfl⟩
  choose z hz using hv
  exact ⟨Matrix.of fun i j => z j i,Matrix.ext fun i j => congrFun (hz j) i⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype Z] in
theorem rectangle_test {V : Type} {A : Matrix X Z ℂ} {B : Matrix Y V ℂ}
    {R : Op (X × Y)} (h : Reader.Pass R) (hp : R.PosSemidef)
    (hu : ∃ T, R * T = A ⊗ₖ B) :
    ∃ (P : Op Z) (Q : Op V), (A ⊗ₖ B)ᴴ * R * (A ⊗ₖ B) = P ⊗ₖ Q := by
  by_cases hr : R = 0
  · exact ⟨0,0,by simp [hr]⟩
  obtain ⟨c,hc,M,he⟩ := h hp hr
  obtain ⟨T,hT⟩ := hu
  have hh : M.rho * (c⁻¹ • T) = A ⊗ₖ B := by
    rw [he,Matrix.mul_smul,Matrix.smul_mul,inv_smul_smul₀ hc,hT]
  obtain ⟨P,Q,hw⟩ := rectangle M ⟨_,hh⟩
  rw [he,Matrix.mul_smul,Matrix.smul_mul] at hw
  exact ⟨c⁻¹ • P,Q,by rw [Matrix.smul_kronecker,← hw,inv_smul_smul₀ hc]⟩

variable {C U : Type} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
  [Nonempty U] {G : Bundle C} {S : Set (Gate G U)} {P : Placement C U X}

omit [Fintype Y] [DecidableEq Y] in
theorem sandwich (H : Pauli.Physical S) (hd : D.PosDef) (hg : P.Allows S D)
    {W : Op (X × X)} (hw : (P.pair P).Allows S W) {A : Matrix X Y ℂ}
    (hu : ∃ T, W * T = A ⊗ₖ A) :
    ∃ (B C : Op Y), (A ⊗ₖ A)ᴴ * expand W (D ⊗ₖ (1 : Op X)) * (A ⊗ₖ A) = B ⊗ₖ C := by
  have hp : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have he : (P.pair P).Allows S (expand W (D ⊗ₖ (1 : Op X))) :=
    (hw.mul (hg.pair hp)).mul (hw.adjoint H.adjoint)
  have hf : (D ⊗ₖ (1 : Op X)).PosDef := hd.kronecker Matrix.PosDef.one
  exact rectangle_test (H.positive _ _ he) (expand_pos _ hf.posSemidef) (gram_lift _ hf hu)

end Positive
end Holant.Channel.Filtration