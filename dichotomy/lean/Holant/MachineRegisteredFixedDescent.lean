import Holant.MachineWeylPhysical
import Holant.MachineRegisteredDecoderSearch

/-! Fixed-line equations are polynomial in the matrix entries and hence
pass through one common integral place to the numerical packet. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix

variable {D O K : Type} [Fintype D] [DecidableEq D] [CommRing O] [Field K]

omit [DecidableEq D] in
theorem fixed_map (ρ : O →+* K) (Q : Matrix (D × D) (D × D) O) (M : Matrix D D O)
    (fixed : Q *ᵥ flat M = flat M) :
    Q.map ρ *ᵥ flat (M.map ρ) = flat (M.map ρ) := by
  funext p
  have eq := congrArg ρ (congrFun fixed p)
  simpa [Matrix.mulVec,dotProduct,flat,map_sum,map_mul] using eq

omit [DecidableEq D] in
theorem fixed_specialize (φ : O →+* ℂ) (injective : Function.Injective φ)
    (ρ : O →+* K) (Q : Matrix (D × D) (D × D) O) (M : Matrix D D O)
    (fixed : Q.map φ *ᵥ flat (M.map φ) = flat (M.map φ)) :
    Q.map ρ *ᵥ flat (M.map ρ) = flat (M.map ρ) := by
  apply fixed_map ρ Q M
  funext p
  apply injective
  have eq := congrFun fixed p
  simpa [Matrix.mulVec,dotProduct,flat,map_sum,map_mul] using eq

end Holant.Oracle.Chart.Weyl
