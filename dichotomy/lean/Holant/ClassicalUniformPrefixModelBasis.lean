import Holant.ClassicalUniformPrefixSurjective
import Holant.ClassicalHistoryIncidence
import Holant.ClassicalControlledMatchedTest

/-! A particular matched model of an intrinsic first-change register
inherits the actual projective packet from its physical block copy. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel Cook.Directed History Slot.Hilbert MatchedSpace
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I C D X F : Type} [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  [∀ i,DecidableEq (B i)] {f : Config B → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype X] [DecidableEq X] [Fintype F] [DecidableEq F] [Nonempty F]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) (U : Matrix X (B j × F) ℂ)

include H in
theorem middle_model_basis (iso : Uᴴ * U = 1)
    (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (dependent : ready.ranks.dependent j (insert W.i W.s))
    (N : Blocks (B j × B j) (Fin K.dim × Fin K.dim)) {c : ℂ} (live : c ≠ 0)
    (rho : N.rho = c • register (W.middleDensity K) (root (reduced f (Bundle.one B j))) (root K.density))
    (copy : h.Has ((Physical.matrices P).pair (Physical.matrices P))
      (expand (lift U ⊗ₖ lift U) (Register.control (block N) (block N)))) :
    ∃ (_ : Zero (Fin N.n)) (_ : AddCommGroup (Fin N.n)) (T : Projective (B j) (Fin N.n)),
      ∀ i,block N i = T.lineProjector i := by
  let _ : Nonempty (Fin K.dim) := ⟨⟨0,K.positiveDim⟩⟩
  let A := root (reduced f (Bundle.one B j))
  let D₀ := root K.density
  let J := register (W.middleDensity K) A D₀
  have hu : IsUnit A := (root_pd (ready.full j)).isUnit
  have hv : IsUnit D₀ := (root_pd K.density_positive).isUnit
  have old : left (W.middleDensity K) = (A*A) ⊗ₖ (D₀*D₀) := by
    rw [show A*A = reduced f (Bundle.one B j) from root_sq (ready.full j).posSemidef,
      show D₀*D₀ = K.density from root_sq K.density_positive.posSemidef]
    exact W.middle_left_independent K nontrivial independent
  have neighbour : skip (W.middleDensity K) = (A*A) ⊗ₖ reduced f (Bundle.one B W.i) := by
    rw [show A*A = reduced f (Bundle.one B j) from root_sq (ready.full j).posSemidef]
    exact W.middle_neighbour_product K nontrivial pair
  have td : trace (D₀*D₀) = 1 := by
    rw [show D₀*D₀ = K.density from root_sq K.density_positive.posSemidef]
    exact W.prefix_density_trace K
  have comm := register_communicates (W.middleDensity K) A D₀ hu hv live
  have positive : (c • J).PosSemidef := by rw [← rho]; exact N.rho_pos
  have full : (left N.rho).PosDef := by
    rw [rho]
    exact full_left positive comm hu hv (W.middle_change_surjective K nontrivial dependent)
  have contains : Contains N.rho (flatten (1 : Op (B j))) (flatten (1 : Op (Fin K.dim))) := by
    rw [rho]
    exact contains_identity comm old
  have unique : UniqueLeft N.rho (flatten (1 : Op (B j))) (flatten (1 : Op (Fin K.dim))) := by
    rw [rho]
    exact unique_left comm hu td neighbour
  have nx : flatten (1 : Op (B j)) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  have ny : flatten (1 : Op (Fin K.dim)) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  obtain ⟨i,s,z,hi,hz⟩ := singleton_block N contains unique nx ny
  let zero : Zero (Fin N.n) := ⟨i⟩
  let _ : Zero (Fin N.n) := zero
  have reference (Z : Op (B j)) : matrixProject (block N 0) Z =
      (trace Z / (Fintype.card (B j) : ℂ)) • (1 : Op (B j)) := by
    change matrixProject (block N i) Z = _
    rw [hi]
    exact projected_identity N.L s hz Z
  let L := MatchedSpace.split N full reference
  obtain ⟨group,T,eq⟩ := h.basis H P iso (Reader.ofBlocks N full)
    (Reader.ofBlocksResolved N full) L (fun _ => rfl) copy
  exact ⟨zero,group,T,eq⟩

include H in
theorem middle_model_basis_of_common_copy {Y : Type} [Fintype Y] [DecidableEq Y]
    (iso : Uᴴ * U = 1) (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (dependent : ready.ranks.dependent j (insert W.i W.s))
    (N : Blocks (B j × B j) (Fin K.dim × Fin K.dim)) {c : ℂ} (live : c ≠ 0)
    (rho : N.rho = c • register (W.middleDensity K) (root (reduced f (Bundle.one B j))) (root K.density))
    (model : Option (Blocks (X × X) Y)) (e : Fin N.n ≃ Fin (branchCount model))
    (lines : ∀ i,expand (lift U) (block N i) = branchLine model (e i))
    (copy : h.Has ((Physical.matrices P).pair (Physical.matrices P))
      (Register.control (branchLine model) (branchLine model))) :
    ∃ (_ : Zero (Fin N.n)) (_ : AddCommGroup (Fin N.n)) (T : Projective (B j) (Fin N.n)),
      ∀ i,block N i = T.lineProjector i := by
  have copyEq : Register.control (branchLine model) (branchLine model) =
      expand (lift U ⊗ₖ lift U) (Register.control (block N) (block N)) := by
    rw [← MatchedSpace.control_expand]
    unfold Register.control
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [← lines i]
  rw [copyEq] at copy
  exact W.middle_model_basis K H h P U iso nontrivial independent pair dependent N live rho copy

end Holant.Pauli.Change.PrefixWindow
