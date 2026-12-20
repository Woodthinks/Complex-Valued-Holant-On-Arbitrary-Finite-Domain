import Holant.MachineTerminalPaddedGauge

/-! A product gauge survives the actual port's axis and letter
renaming, with only singleton padding absorbed into its scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]
  {A : I → Type} {B : J → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)] {d : ℕ}
  (axis : J ≃ I) (cell : ∀ j,B j ≃ A (axis j))
  (words : Word B ≃ Word A) (reads : ∀ x j,words x (axis j) = cell j (x j))
  (number : I ↪ Fin d) (bound : ∀ i,Fintype.card (A i) ≤ d)

local notation "s" => (paddedShape number (nativeSize bound))
local notation "e" => (paddedWordEquiv number bound)

def renamedRealGauge (X : ∀ i : Fin d,Matrix (ShapeLetter s i) (ShapeLetter s i) K)
    (j : J) : Matrix (B j) (B j) K :=
  (realSlotGauge number bound X (axis j)).submatrix (cell j) (cell j)

include reads in
omit [DecidableEq I] [DecidableEq J] [(j : J) → Fintype (B j)] [∀ (j : J), Nonempty (B j)] in
theorem renamed_padded_gauge (X : ∀ i : Fin d,Matrix (ShapeLetter s i) (ShapeLetter s i) K) :
    (kron X).submatrix (e ∘ words) (e ∘ words) =
      missingSlotScale number bound X • kron (renamedRealGauge axis cell number bound X) := by
  have renamed : (kron (realSlotGauge number bound X)).submatrix words words =
      kron (renamedRealGauge axis cell number bound X) := by
    ext a b
    change (∏ i,realSlotGauge number bound X i (words a i) (words b i)) = _
    rw [← axis.prod_comp (fun i => realSlotGauge number bound X i (words a i) (words b i))]
    simp [reads,renamedRealGauge,kron,Matrix.submatrix_apply]
  have eq := congrArg (fun T => T.submatrix words words) (padded_gauge_reindex number bound X)
  simpa [Matrix.submatrix_submatrix,Matrix.submatrix_smul,renamed] using eq

omit [DecidableEq I] [Fintype J] [DecidableEq J] [∀ (j : J), Nonempty (B j)] in
theorem renamedRealGauge_inverse
    (X Z : ∀ i : Fin d,Matrix (ShapeLetter s i) (ShapeLetter s i) K)
    (inverse : ∀ i,X i * Z i = 1) (j : J) :
    renamedRealGauge axis cell number bound X j * renamedRealGauge axis cell number bound Z j = 1 := by
  rw [renamedRealGauge,renamedRealGauge,Matrix.submatrix_mul_equiv,
    realSlotGauge_inverse number bound X Z inverse,Matrix.submatrix_one_equiv]

end Holant.Oracle.Chart.JointFrame
