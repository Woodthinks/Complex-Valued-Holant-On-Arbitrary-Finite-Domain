import Holant.ClassicalHistoryFilter
import Holant.ClassicalUniformPrefixFilteredGate
import Holant.ClassicalUniformPrefixRegistered
import Holant.ClassicalUniformPrefixPowerReindex

/-! The common physical filtered support, reindexed to the two matrix
wires, is exactly the embedded first-change register. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel Cook.Directed History Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I C D : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  [∀ i,DecidableEq (B i)] {f : Config B → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D (B j)) (Q : Placement C D (Slice B W.s))
  (T : Placement C D (B W.i))

theorem middle_root_product : root (K.jointDensity (j := j)) =
    root (reduced f (Bundle.one B j)) ⊗ₖ root K.density := by
  apply (CFC.sqrt_eq_iff _ _ K.joint_density_positive.posSemidef.nonneg
    ((root_psd (reduced f (Bundle.one B j))).kronecker (root_psd K.density)).nonneg).mpr
  rw [← Matrix.mul_kronecker_mul,root_sq (ready.full j).posSemidef,
    root_sq K.density_positive.posSemidef]
  rfl

theorem middle_support_reorder :
    (powerAt (History.positivity (W.middleDensity K)
      (root (K.jointDensity (j := j)))⁻¹) 0).submatrix
        (weave (B j) (B j) (Fin K.dim) (Fin K.dim))
        (weave (B j) (B j) (Fin K.dim) (Fin K.dim)) = W.middleRegister K := by
  let J := root (reduced f (Bundle.one B j)) ⊗ₖ root K.density
  have hermitian : (J⁻¹)ᴴ = J⁻¹ := by
    unfold J
    rw [← W.middle_root_product K,Matrix.conjTranspose_nonsing_inv,root_star]
  have gram : positive (W.middleDensity K) (root (reduced f (Bundle.one B j))) (root K.density) =
      (History.filtered (W.middleDensity K) J⁻¹).submatrix
        (weave (B j) (B j) (Fin K.dim) (Fin K.dim))
        (weave (B j) (B j) (Fin K.dim) (Fin K.dim)) := by
    simpa only [History.filtered,J] using (Physical.gram_matrix (R := W.middleDensity K)
      (H := root (reduced f (Bundle.one B j))) (G := root K.density) hermitian)
  have power := Channel.powerAt_submatrix_equiv
    (History.positivity (W.middleDensity K) J⁻¹)
    (weave (B j) (B j) (Fin K.dim) (Fin K.dim)) 0
  rw [W.middle_root_product K]
  exact power.trans (History.power_eq _ (positive_psd (W.middleDensity K)
    (root (reduced f (Bundle.one B j))) (root K.density)) gram.symm 0)

include H in
/-- A density gate at the original prefix positions supplies the
isometrically embedded intrinsic register at the same history. -/
theorem middle_register_has (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (densityGate : h.Has ((P.pair Q).pair T) W.density) :
    h.Has ((Physical.matrices P).pair (Physical.matrices Q))
      (expand ((1 : Op (B j × B j)) ⊗ₖ paired K.inclusion K.inclusion) (W.middleRegister K)) := by
  have gate := W.middle_filtered_support_has K H h P Q T nontrivial independent densityGate
  have grouped := History.regroup gate
  rw [Slot.Spread.reorder _ _ _ (weave (B j) (B j) (Fin K.dim) (Fin K.dim)),
    PrefixSupport.jointInclusion,weave_joint_inclusion,W.middle_support_reorder K] at grouped
  exact grouped

include H in
theorem middle_first_change_split (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (dependent : ready.ranks.dependent j (insert W.i W.s))
    (densityGate : h.Has ((P.pair Q).pair T) W.density) :
    ∃ (c : ℂ) (N : Blocks (B j × B j) (Fin K.dim × Fin K.dim))
      (_ : Zero (Fin N.n)), c ≠ 0 ∧ N.rho = c • W.middleRegister K ∧
      ∃ L : Splitting (B j) (Fin N.n),
        ∀ i,L.proj i = matrixProject (MatchedSpace.block N i) := by
  exact W.middle_extract_physical K H h (Physical.matrices P) (Physical.matrices Q)
    nontrivial independent pair dependent
    (W.middle_register_has K H h P Q T nontrivial independent densityGate)

end Holant.Pauli.Change.PrefixWindow
