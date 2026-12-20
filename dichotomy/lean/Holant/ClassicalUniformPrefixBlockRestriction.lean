import Holant.ClassicalInsideBlocks
import Holant.ClassicalControlledBlockSpan

/-! Restrict the matched model of a common physical prefix gate to
its intrinsic slot coordinates, retaining every block index. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel MatchedSpace
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (U : Matrix X A ℂ) (V : Matrix Y B ℂ)
  (model : Option (Blocks X Y)) (W : Op (X × Y)) (R : Op (A × B))

omit [DecidableEq X] [DecidableEq Y] in
theorem branch_restricted_blocks (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (positive : W.PosSemidef) (live : W ≠ 0)
    (rho : branchRho model = (trace W)⁻¹ • W)
    {c : ℂ} (embed : W = c • expand (U ⊗ₖ V) R) :
    ∃ (N : Blocks A B) (e : Fin N.n ≃ Fin (branchCount model)),
      N.rho = ((trace W)⁻¹ * c) • R ∧
      ∀ i,expand U (block N i) = branchLine model (e i) := by
  have traceLive : trace W ≠ 0 := mt positive.trace_eq_zero_iff.mp live
  have normalizedLive : (trace W)⁻¹ • W ≠ 0 :=
    smul_ne_zero (inv_ne_zero traceLive) live
  cases model with
  | none =>
      have impossible : (trace W)⁻¹ • W = 0 := by simpa [branchRho] using rho.symm
      exact False.elim (normalizedLive impossible)
  | some M =>
      have Mshape : M.rho = expand (U ⊗ₖ V) (((trace W)⁻¹ * c) • R) := by
        rw [expand_scalar,← smul_smul,← embed]
        simpa [branchRho] using rho
      obtain ⟨N,e,eq,blocks⟩ := Inside.restricted_blocks M hu hv Mshape
      exact ⟨N,e,eq,blocks⟩

end Holant.Pauli.History
