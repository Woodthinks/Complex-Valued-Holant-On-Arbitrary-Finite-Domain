import Holant.MachineScanPurify

/-! A primal array and its transposed partner over arbitrary coefficient rings. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [CommRing K]


variable {L : Type} [Field L] (φ : K →+* L) (e : X ≃ Y × R)
  (Q A B : Matrix (Pair X) (Pair X) K) (f : X → K)

omit [DecidableEq X] [Fintype X] in
theorem rewire_map {Y' Z' : Type} (P : Matrix X Y K) (u : Y' → X) (w : Z' → Y) :
    (P.submatrix u w).map φ = (P.map φ).submatrix u w := rfl

theorem quad_map : (quad Q).map φ = quad (Q.map φ) := by
  rw [quad,quad,Matrix.map_mul,rewire_map,Transfer.pair_map,Transfer.pair_map,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem array_map : (array e Q A B f).map φ =
    array e (Q.map φ) (A.map φ) (B.map φ) (φ ∘ f) := by
  have h (M : Matrix (Reordered X) (Blank X) K) :
      (expose e M).map φ = expose e (M.map φ) := rfl
  simp only [array,h,stage₂,stage,raw,Matrix.map_mul,rewire_map,Transfer.pair_map,
    Matrix.map_one _ (map_zero _) (map_one _),quad_map]
  rfl

theorem array_scale (c : K) : array e Q A B (c • f) = c • array e Q A B f := by
  have k : ket (c • f) = c • ket f := rfl
  have h (M : Matrix (Reordered X) (Blank X) K) : expose e (c • M) = c • expose e M := rfl
  have z (M : Matrix (Four X) (Blank X) K) :
      (c • M).submatrix (order X) id = c • M.submatrix (order X) id := rfl
  simp only [array,stage₂,stage,raw,k,Matrix.smul_kronecker,Matrix.kronecker_smul,
    Matrix.mul_smul,z,h]

variable {S T U : Channel.Op (Pair X)} {x : X → ℂ}
theorem dual (hs : Sᴴ = S) (ht : Tᴴ = T) (hu : Uᴴ = U) :
    (array e Sᵀ Tᵀ Uᵀ (star x))ᵀ = (array e S T U x)ᴴ := by
  have g {M : Channel.Op (Pair X)} (a : Mᴴ = M) : M.map (starRingEnd ℂ) = Mᵀ := by
    exact congrArg Matrix.transpose a
  have z := array_map (starRingEnd ℂ) e S T U x
  rw [g hs,g ht,g hu] at z
  exact congrArg Matrix.transpose z.symm

end Holant.Oracle.Chart.Purify
