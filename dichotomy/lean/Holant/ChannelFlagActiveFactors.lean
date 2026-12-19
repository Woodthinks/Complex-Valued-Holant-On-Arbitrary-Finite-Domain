import Holant.ChannelFlagFactors
import Holant.ChannelFlagKron

/-!
# Powers on sectors of a partially occupied wire

The density may be singular outside the selected sector. A supported
inverse supplies the required preimage for the sandwich test.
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

variable {C U : Type} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
  [Nonempty U] {G : Bundle C} {S : Set (Gate G U)} {P : Placement C U X}

omit [Fintype Y] [DecidableEq Y] in
theorem gram_preimage (W : Op X) (hd : D.PosSemidef) {J : Matrix X Y ℂ}
    (h : ∃ T, W * D * T = J) : ∃ T, expand W D * T = J := by
  obtain ⟨T,rfl⟩ := h
  have he : expand W D = W * root D * (W * root D)ᴴ := by
    rw [Matrix.conjTranspose_mul,root_star,← Matrix.mul_assoc,Matrix.mul_assoc W,
      root_sq hd,expand]
  let V := root D * T
  have hV : W * D * T = (W * root D) * V := by
    unfold V
    rw [← Matrix.mul_assoc,Matrix.mul_assoc W (root D) (root D),root_sq hd]
  rw [hV,he]
  have hv (j : Y) : (W * root D) *ᵥ (fun i => V i j) ∈
      LinearMap.range (W * root D * (W * root D)ᴴ).mulVecLin := by
    rw [gram_image]
    exact ⟨_,rfl⟩
  choose z hz using hv
  exact ⟨Matrix.of fun i j => z j i,Matrix.ext fun i j => congrFun (hz j) i⟩

theorem transfer (H : Pauli.Physical S) (hd : D.PosSemidef) (hg : P.Allows S D)
    {W : Op (X × X)} (hw : (P.pair P).Allows S W) (hws : Wᴴ = W)
    {A : Matrix X Y ℂ} (hi : Aᴴ * A = 1) (hl : powerAt hd 0 * A = A)
    {F : Op (Y × Y)} (hf : F * F = 1) (hs : Fᴴ = F)
    (ha : W * (A ⊗ₖ A) = (A ⊗ₖ A) * F) :
    ∃ B C : Op Y, (Aᴴ * D * A) ⊗ₖ (1 : Op Y) = F * (B ⊗ₖ C) * F := by
  have hp : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have he : (P.pair P).Allows S (expand W (D ⊗ₖ (1 : Op X))) :=
    (hw.mul (hg.pair hp)).mul (hw.adjoint H.adjoint)
  have hd' : (D ⊗ₖ (1 : Op X)).PosSemidef := hd.kronecker Matrix.PosSemidef.one
  have hi' : D * powerAt hd (-1) = powerAt hd 0 := by
    rw [← add_neg_cancel (1 : ℝ),← powerAt_mul,powerAt_one]
  have hx : W * (D ⊗ₖ (1 : Op X)) * (((powerAt hd (-1) * A) ⊗ₖ A) * F) = A ⊗ₖ A := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (D ⊗ₖ _),← Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc D (powerAt hd (-1)),hi',hl,Matrix.one_mul,← Matrix.mul_assoc,ha,Matrix.mul_assoc,
      hf,Matrix.mul_one]
  obtain ⟨B,C,h⟩ := rectangle_test (H.positive _ _ he) (expand_pos _ hd')
    (gram_preimage W hd' ⟨_,hx⟩)
  have ha' := congrArg Matrix.conjTranspose ha
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hws,hs] at ha'
  refine ⟨B,C,?_⟩
  rw [expand,hws,← Matrix.mul_assoc,← Matrix.mul_assoc,ha'] at h
  simp only [Matrix.mul_assoc] at h
  rw [ha] at h
  have hm : (A ⊗ₖ A)ᴴ * (D ⊗ₖ (1 : Op X)) * (A ⊗ₖ A) = (Aᴴ * D * A) ⊗ₖ (1 : Op Y) := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,hi]
  rw [← h,← hm]
  simp only [Matrix.mul_assoc]
  rw [hf,Matrix.mul_one,← Matrix.mul_assoc F F,hf,Matrix.one_mul]


theorem supported_factors (L : Slot.Grid E) (H : Pauli.Physical S)
    (hd : D.PosSemidef) (hg : P.Allows S D) (h : Sectors E)
    (hw : ∀ i, (P.pair P).Allows S (L.gate {i})) (j : J)
    (hs : powerAt hd 0 * L.V j = L.V j) (hp : ((L.V j)ᴴ * D * L.V j).PosDef) :
    ∃ (z : ℂ) (A : ∀ i, Op (L.T j i)), 0 < z ∧
      (L.V j)ᴴ * D * L.V j = z • Change.kron A ∧ ∀ i, (A i).PosDef := by
  let A := (L.V j)ᴴ * D * L.V j
  let t : Change.Config (L.T j) := fun i => Classical.choice (L.live j i)
  refine ⟨A t t,slotPart A t,hp.diag_pos,?_,slotPart_pos hp t⟩
  exact slot_product hp (fun i => transfer H hd hg (hw i) (gate_star L {i})
    (L.iso j) hs (swap_square {i}) (swap_star {i}) (gate_action L h j {i})) t

end Positive
end Holant.Channel.Filtration