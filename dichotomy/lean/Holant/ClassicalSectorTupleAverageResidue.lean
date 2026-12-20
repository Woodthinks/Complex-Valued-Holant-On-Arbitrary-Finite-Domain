import Holant.ClassicalSectorTupleAverage
import Holant.ScalarRegisteredResidue

/-! Residue composition for a free sector tuple. A physical reader for
each bounded component supplies one factor; no default-value predicate
is imposed on the other components. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open ClassicalSum
open scoped Classical
attribute [local instance] tupleSort

variable {K : Type} [Fintype K] [DecidableEq K]
  {L : K → Type} [∀ k,Fintype (L k)]
  {σ I A F : Type} {D : σ → Type} [∀ t,Fintype (D t)] [Fintype I]
  [CommRing A] [Field F] {s : I → σ} (C : Family D)
  (φ : A →+* ℂ) (ρ : A →+* F)
  (tag : Tuple D s → K) (row : Tuple D s → ∀ k,L k)
  (weight : ∀ k,L k → F)

theorem averageValue_residue
    (component : ∀ j,C.residue φ ρ s
      (fun x => averageFactor (tag x) (weight (tag x)) j (row x j))) :
    C.residue φ ρ s (fun x => averageValue (tag x) (weight (tag x)) (row x)) := by
  exact C.residue_prod φ ρ (fun j x => averageFactor (tag x) (weight (tag x)) j (row x j)) component

end Holant.Pauli.Display.SectorTuple
