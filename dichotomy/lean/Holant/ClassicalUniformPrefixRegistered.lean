import Holant.ClassicalUniformPrefixSurjective
import Holant.ClassicalUniformPrefixMatched

/-! At any fixed first change, a physical matched test of the embedded
filtered register yields the actual intrinsic KMS splitting. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel Cook.Directed History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I C D : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  [∀ i,DecidableEq (B i)] {f : Config B → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D (B j × B j))
  (Q : Placement C D (Slice B W.s × Slice B W.s))

def middleRegister : Op ((B j × B j) × (Fin K.dim × Fin K.dim)) :=
  register (W.middleDensity K) (root (reduced f (Bundle.one B j))) (root K.density)

theorem middleRegister_positive : (W.middleRegister K).PosSemidef :=
  powerAt_pos (positive_psd (W.middleDensity K) (root (reduced f (Bundle.one B j)))
    (root K.density)) 0

theorem middleRegister_live (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s) : W.middleRegister K ≠ 0 := by
  let _ : Nonempty (Fin K.dim) := ⟨⟨0,K.positiveDim⟩⟩
  apply register_live (W.middleDensity K) _ _
    (root_pd (ready.full j)).isUnit (root_pd K.density_positive).isUnit
  rw [root_sq (ready.full j).posSemidef,root_sq K.density_positive.posSemidef]
  exact W.middle_left_independent K nontrivial independent

include H in
theorem middle_extract_physical (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (dependent : ready.ranks.dependent j (insert W.i W.s))
    (available : h.Has (P.pair Q)
      (expand ((1 : Op (B j × B j)) ⊗ₖ paired K.inclusion K.inclusion) (W.middleRegister K))) :
    ∃ (c : ℂ) (N : Blocks (B j × B j) (Fin K.dim × Fin K.dim))
      (_ : Zero (Fin N.n)), c ≠ 0 ∧ N.rho = c • W.middleRegister K ∧
      ∃ T : Splitting (B j) (Fin N.n),
        ∀ i,T.proj i = matrixProject (MatchedSpace.block N i) := by
  obtain ⟨c,live,matched⟩ := History.matched_of_embedded H h P Q
    (1 : Op (B j × B j)) (paired K.inclusion K.inclusion) (by simp)
    (paired_isometry K.isometry) (W.middleRegister_positive K)
    (W.middleRegister_live K nontrivial independent) available
  obtain ⟨N,z,eq,T,eqT⟩ := W.middle_extract_matched K nontrivial independent pair
    (W.middle_change_surjective K nontrivial dependent) live matched
  exact ⟨c,N,z,live,eq,T,eqT⟩

end Holant.Pauli.Change.PrefixWindow
