import Holant.ClassicalActive

/-!
# Partial traces after independent isometries

Taking one reduced density commutes with isometric inclusion on all
other positions. Consequently the simultaneous support restriction
has full one-position supports in every local ket.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

open Bundle

variable {I : Type} [Fintype I] [DecidableEq I] {X Y : I → Type}
  [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (U : ∀ i, Matrix (X i) (Y i) ℂ)

abbrev Other (j : I) := ({j}ᶜ : Finset I)

def restMap (j : I) : Matrix (Slice X (Other j)) (Slice Y (Other j)) ℂ :=
  kron (X := fun i : Other j => X i) (Y := fun i : Other j => Y i)
    (fun i => U i)

def readOne (X : I → Type) [∀ i, Nonempty (X i)] (j : I) :=
  (one X j).split (view X (Other j)) rfl

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
theorem split_entry (j : I) (x : Config X) (y : Config Y) :
    kron U x y = (U j ⊗ₖ restMap U j) (readOne X j x) (readOne Y j y) := by
  let w := fun i => U i (x i) (y i)
  change (∏ i, w i) = w j * ∏ i : Other j, w i
  rw [Finset.prod_coe_sort,← Finset.prod_mul_prod_compl {j} w,Finset.prod_singleton]

omit [∀ i, Fintype (X i)] in
theorem reshape (g : Config Y → ℂ) (j : I) :
    (kron U *ᵥ g) ∘ (readOne X j).symm =
      (U j ⊗ₖ restMap U j) *ᵥ (g ∘ (readOne Y j).symm) := by
  funext x
  refine Fintype.sum_equiv (readOne Y j) _ _ fun y => ?_
  dsimp only
  rw [split_entry,Equiv.apply_symm_apply,Function.comp_apply,Equiv.symm_apply_apply]

theorem reduced_one (f : Config X → ℂ) (j : I) :
    reduced f (one X j) =
      left (vecMulVec (f ∘ (readOne X j).symm) (star (f ∘ (readOne X j).symm))) := by
  ext x y
  rw [reduced_entry f _ (view X (Other j)) rfl]
  rfl

variable [∀ i, DecidableEq (Y i)]

omit [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] [∀ i, Fintype (Y i)] in
theorem rest_iso (hu : ∀ i, (U i)ᴴ * U i = 1) (j : I) :
    (restMap U j)ᴴ * restMap U j = 1 :=
  kron_iso _ (fun i => hu i)

theorem reduced_expand (hu : ∀ i, (U i)ᴴ * U i = 1) (g : Config Y → ℂ) (j : I) :
    reduced (kron U *ᵥ g) (one X j) = expand (U j) (reduced g (one Y j)) := by
  rw [reduced_one,reshape,reduced_one,← left_expand _ (rest_iso U hu j),expand,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

end Change

open Cook.Directed

namespace Sites

open Change

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

instance kept_live (p : Σ v, I v) : Nonempty (N.Kept p) :=
  ⟨⟨0,(N.oriented p).positive⟩⟩

theorem lifted (p : Σ v, I v) :
    N.rho p = Channel.expand (N.inclusion p) (marginal I N.Kept N.activeKet p) := by
  obtain ⟨v,i⟩ := p
  change reduced (N.ket v) (Change.Bundle.one (Local I B v) i) = _
  rw [← N.local_restore v]
  exact reduced_expand (X := Local I B v) (Y := Local I N.Kept v)
    (fun j => N.inclusion ⟨v,j⟩) (fun j => (N.oriented ⟨v,j⟩).iso) (N.activeKet v) i

theorem full (p : Σ v, I v) : (marginal I N.Kept N.activeKet p).PosDef := by
  apply Assembly.faithful (Change.reduced_psd _ _)
  apply le_antisymm (Matrix.rank_le_card_width _)
  have he : Fintype.card (N.Kept p) = (N.rho p).rank := by
    exact (Fintype.card_fin _).trans (N.oriented p).dim.symm
  rw [he,N.lifted,Channel.expand]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Sites

end Holant.Pauli

