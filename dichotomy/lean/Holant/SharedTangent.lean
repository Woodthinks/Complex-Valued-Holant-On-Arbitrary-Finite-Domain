import Holant.SharedPush

/-! Tangent directions are stable under a physical push. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Assembly
open Matrix Channel Cook.Directed Change
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D I X Y : Type} [Fintype I] [DecidableEq I]
  {B K : I → Type} [∀ i, Fintype (B i)] [∀ i, Fintype (K i)]
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
  [Fintype C] [DecidableEq C] [Fintype D] {base : Cook.Directed.Bundle C}
  {s : Finset I} {j : I} {P : ∀ i, Placement C D (B i)}
  {S : Set (Gate base D)} {U : ∀ i, Matrix (B i) (K i) ℂ} {g : Config K → ℂ}


variable [DecidableEq D] [Nonempty D]

theorem Included.push_tangent (h : Included P S U g) (H : Physical S)
    (i j : I) (hij : i ≠ j) (hf : (reduced g (Change.Bundle.one K i)).PosDef)
    {N : Op (K j)} (hn : N ∈ Mixing.tangent (returns (P j) S (U j))) :
    push (reduced g ((Change.Bundle.one K i).pair (Change.Bundle.one K j)
      (by simpa using hij) rfl)) N ∈ Mixing.tangent (returns (P i) S (U i)) := by
  let : ∀ i, DecidableEq (B i) := fun _ => Classical.decEq _
  have hd : Disjoint ({i} : Finset I) {j} := by simpa using hij
  let Y := (Change.Bundle.one K i).pair (Change.Bundle.one K j) hd rfl
  let Q := (P i).pair (P j)
  let V := U i ⊗ₖ U j
  let R := reduced g Y
  have hl : (left R).PosDef := by unfold R Y; rwa [reduced_left]
  have hR : R ∈ returns Q S V :=
    h.marginal ((single P i).pair (single P j) hd rfl)
      ((Along.single U h.iso i).pair (Along.single U h.iso j) hd rfl)
  have hv : Vᴴ * V = 1 := by
    rw [show V = U i ⊗ₖ U j from rfl, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul,h.iso,h.iso,Matrix.one_kronecker_one]
  have hlm {M : Op (K i × K j)} (hm : M ∈ returns Q S V) :
      left M ∈ returns (P i) S (U i) := by
    change (P i).Allows S (Channel.expand (U i) (left M))
    rw [← left_expand _ (h.iso j)]
    exact Placement.Allows.left hm
  apply Mixing.tangent_linear (push R) _ (push_one hl) hn
  intro T ht
  apply Interpolation.subset_cone
  refine ⟨_,?_,rfl⟩
  change contraction R Tᵀ * (left R)⁻¹ ∈ _
  rw [contraction_left,← powerAt_inverse hl]
  apply returns.mul (h.iso i) _ (returns.power H (h.iso i) (hlm hR) hl.posSemidef _)
  apply hlm (returns.mul hv hR _)
  change Q.Allows S (Channel.expand V _)
  unfold V
  rw [expand_pair]
  exact Placement.Allows.pair (returns.one (h.gate i)) ht

end Holant.Pauli.Assembly
