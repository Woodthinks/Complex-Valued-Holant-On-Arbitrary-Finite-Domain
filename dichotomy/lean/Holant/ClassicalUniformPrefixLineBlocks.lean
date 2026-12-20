import Holant.ClassicalControlledBlockSpan
import Holant.ClassicalCenterOrder

/-! A matched left marginal supported on one line has exactly that
line as every nonzero central block. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Conditional.Sectors
open Matrix Channel History
open scoped Classical MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {Q : I → Op X} (sectors : Sectors Q) (v : X → ℂ)

include sectors in
omit [DecidableEq I] in
theorem each_eq_line (total : (∑ i,Q i) = Route.line v) (i : I) : Q i = Route.line v := by
  let L := Route.line v
  have lHerm : Lᴴ = L := (Route.line_pos v).isHermitian.eq
  have lIdem : L * L = L := Route.line_idem v
  have fix : L * Q i = Q i := by
    rw [show L = Route.line v from rfl,← total]
    exact sectors.sum_fix i
  have subset : LinearMap.range (Q i).mulVecLin ≤ LinearMap.range L.mulVecLin := by
    rintro _ ⟨w,rfl⟩
    refine ⟨Q i *ᵥ w,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,fix,Matrix.mulVecLin_apply]
  have existsNonzero : ∃ w : X → ℂ, Q i *ᵥ w ≠ 0 := by
    by_contra! none
    apply sectors.live i
    apply Matrix.mulVec_injective
    funext w
    simpa using none w
  obtain ⟨w,hw⟩ := existsNonzero
  have member : Q i *ᵥ w ∈ LinearMap.range L.mulVecLin := subset ⟨w,rfl⟩
  obtain ⟨c,hc⟩ := (Route.line_image v _).mp member
  have cLive : c ≠ 0 := by
    intro zero
    apply hw
    rw [hc,zero,zero_smul]
  have vMember : v ∈ LinearMap.range (Q i).mulVecLin := by
    refine ⟨c⁻¹ • w,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_smul,hc,smul_smul,inv_mul_cancel₀ cLive,one_smul]
  have other : LinearMap.range L.mulVecLin ≤ LinearMap.range (Q i).mulVecLin := by
    intro x hx
    obtain ⟨d,rfl⟩ := (Route.line_image v x).mp hx
    exact Submodule.smul_mem _ _ vMember
  exact orthogonalProjection_eq_of_range (sectors.adj i) lHerm (sectors.idem i) lIdem
    (le_antisymm subset other)

end Holant.Pauli.Conditional.Sectors

namespace Holant.Pauli.MatchedSpace
open Matrix Channel Conditional
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (N : Blocks X Y) (v : X → ℂ)

omit [DecidableEq Y] in
theorem blocks_eq_of_left_line (support : SupportOf (left N.rho) (Route.line v)) :
    ∀ i,block N i = Route.line v := by
  have total : (∑ i,block N i) = Route.line v := Center.total support
  exact (Center.sector_list N).each_eq_line v total

end Holant.Pauli.MatchedSpace
