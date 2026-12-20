import Holant.ChannelFlagIntegralPaths

/-! Integral weights and coordinate restriction commute with the two
maps used to read a retained matrix. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Link.Reads
open Matrix

variable {O L K X Y Z W : Type} [CommRing O] [Field L] [Field K]
    {φ : O →+* L} {ρ : O →+* K}
    {A : Matrix X Y L} {B : Matrix X Y K}

theorem restrict_matrix (h : Reads φ ρ A B) (i : Z → X) (j : W → Y) :
    Reads φ ρ (A.submatrix i j) (B.submatrix i j) := by
  obtain ⟨H,c,hA,hB⟩ := h
  exact ⟨H.submatrix i j,c,congrArg (fun M => M.submatrix i j) hA,
    congrArg (fun M => M.submatrix i j) hB⟩

theorem ring_weight (h : Reads φ ρ A B) (r : O) :
    Reads φ ρ A (ρ r • B) := by
  obtain ⟨H,c,hA,hB⟩ := h
  refine ⟨r • H,φ r * c,?_,?_⟩
  · rw [← smul_smul,← hA]
    ext
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  · rw [← hB]
    ext
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

end Holant.Channel.Filtration.Link.Reads
