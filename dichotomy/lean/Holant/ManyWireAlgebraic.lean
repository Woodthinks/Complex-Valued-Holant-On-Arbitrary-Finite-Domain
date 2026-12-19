import Holant.ManyWireField
import Holant.FourPortRankTransfer

/-! The single-wire outputs themselves are cut out by complex
polynomials, so the exact rank criterion has no topology premise. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Channel Pauli Interpolation Matrix

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {B : Bundle C} {S : Set (Gate B D)}

omit [DecidableEq D] [Nonempty D] in
theorem singleWireOutputs_hull (S : Set (Gate B D)) (i : C × Bool) :
    hull (singleWireOutputs S i) = singleWireOutputs S i := by
  let P := (spot D i).pair (spot D i)
  let f := fun T : Four D => tab (P.encode (fourOfGate.symm T))
  let A := scaling (tab '' {M | Shape S P.bundle M})
  have he : singleWireOutputs S i = {T | P.Allows S (fourOfGate.symm T)} := by
    ext T
    constructor
    · rintro ⟨M,hM,rfl⟩
      change P.Allows S M at hM
      change P.Allows S (fourOfGate.symm (fourOfGate M))
      rwa [Equiv.symm_apply_apply]
    · intro hT
      exact ⟨fourOfGate.symm T,hT,Equiv.apply_symm_apply _ _⟩
  refine Set.Subset.antisymm ?_ (subset_hull _)
  rw [he]
  intro T hT
  change f T ∈ hull A
  exact hull_substitution (f := f) (T := A) (fun _ => Regular.var _) (fun _ hx => hx) hT

theorem physical_iff_algebraic_wireRanks
    (identity : 1 ∈ S) (ports : ∀ c, Nonempty (B.port c))
    (adjoint : ∀ M ∈ S, OpenCone S B Mᴴ) :
    Physical S ↔ ∀ i, NoFourPortRankLoss (singleWireOutputs S i) :=
  physical_iff_noFourPortRankLoss identity ports adjoint
    (fun i r => closure_eq_hull_fourPortStratum (singleWireOutputs_hull S i) r)

end Holant.Many
