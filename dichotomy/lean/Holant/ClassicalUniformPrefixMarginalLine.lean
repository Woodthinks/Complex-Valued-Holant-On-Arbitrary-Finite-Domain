import Holant.ClassicalUniformPrefixMarginalRange
import Holant.ClassicalControlledBlockSpan

/-! Slice information determines a rank-one positive marginal support. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel History
open scoped Classical MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem left_support_line {P : Op (X × Y)} (positive : P.PosSemidef) (v : X → ℂ)
    (all : ∀ w ∈ LinearMap.range P.mulVecLin, ∀ y : Y, ∃ c : ℂ, (fun x => w (x,y)) = c • v)
    (contains : ∃ w ∈ LinearMap.range P.mulVecLin, ∃ y : Y, (fun x => w (x,y)) = v) :
    SupportOf (left P) (Route.line v) := by
  have range : LinearMap.range (left P).mulVecLin = LinearMap.range (Route.line v).mulVecLin := by
    rw [left_range_slices positive]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,y,rfl⟩
      exact (Route.line_image v _).mpr (all w hw y)
    · intro w hw
      obtain ⟨c,rfl⟩ := (Route.line_image v w).mp hw
      obtain ⟨z,hz,y,eq⟩ := contains
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨z,hz,y,eq.symm⟩
  have p : (left P).PosSemidef := left_pos positive
  have proj : powerAt p 0 = Route.line v := by
    apply History.orthogonalProjection_eq_of_range (powerAt_pos p 0).isHermitian.eq
      (Route.line_pos v).isHermitian.eq ?_ (Route.line_idem v)
    · exact (power_range p).trans range
    · rw [powerAt_mul,zero_add]
  simpa [proj] using powerAt_support p

end Holant.Pauli.Change
