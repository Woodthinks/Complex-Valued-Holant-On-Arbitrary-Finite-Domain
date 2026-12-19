import Holant.ClassicalFiniteCover
import Holant.ClassicalFiniteSeparation

/-!
# Uniform finite forms for linear unitary groups

An exponent bound permits a single finite algebraic menu in each
dimension. The same unitary places all elements of a given group in
the menu and preserves any prescribed labels transported by the action.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def rotate (k : X ≃ Y) : Rot X →* Rot Y where
  toFun U := ⟨U.val.submatrix k.symm k.symm,Matrix.mem_unitaryGroup_iff'.mpr (by
    have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      h,Matrix.submatrix_one_equiv])⟩
  map_one' := Subtype.ext (Matrix.submatrix_one_equiv k.symm)
  map_mul' U V := Subtype.ext (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem group_cover (X : Type) [Fintype X] [DecidableEq X] {e : ℕ} (he : 0 < e) :
    ∃ M : Menu, ∀ (G : Subgroup (Rot X)) (L : Type) (ℓ : X → L),
      (∀ U : G, U.val.val^e = 1) →
      (∀ U : G, ∀ x y z, U.val.val x z ≠ 0 → U.val.val y z ≠ 0 → ℓ x = ℓ y) →
      ∃ V : Rot X, Preserves ℓ V.val ∧
        ∀ U : G, ∀ x y, (V.val * U.val.val * V.valᴴ) x y ∈ M.values := by
  obtain ⟨N,hN⟩ := bounded_order X he
  choose T ht using (fun n : Fin N => table_cover (Fin (n.val+1)) X)
  refine ⟨Menu.combine T,fun G L ℓ hg hl => ?_⟩
  obtain ⟨j⟩ := hN G hg
  let : Fintype G := Fintype.ofInjective j j.injective
  have hsize : Fintype.card G ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ j.injective
  have hp : 0 < Fintype.card G := Fintype.card_pos
  let n : Fin N := ⟨Fintype.card G - 1,by omega⟩
  let k := Fintype.equivFinOfCardEq (α := ↥G)
    (show Fintype.card ↥G = n.val+1 by dsimp [n]; omega)
  let p := fun i => (k.symm.trans (Equiv.mulLeft (k.symm i))).trans k
  let A := fun i => (k.symm i).val.val
  have u : ∀ i, (A i)ᴴ * A i = 1 := fun i =>
    Matrix.mem_unitaryGroup_iff'.mp (k.symm i).val.property
  have m : ∀ i j, A i * A j = A (p i j) := by
    intro i j
    simp only [A,p,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  obtain ⟨V,hV,w⟩ := ht n p A L ℓ u m (fun i => hl (k.symm i))
  refine ⟨V,hV,fun U x y => Menu.include T n ?_⟩
  simpa only [A,Equiv.symm_apply_apply] using w (k U) x y

end FiniteForm

end Holant.Pauli

