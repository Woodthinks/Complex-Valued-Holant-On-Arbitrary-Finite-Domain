import Holant.ClassicalFiniteGroup
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Uniformity under reindexing and bounded dimensions

Both matrix dimensions and the exponent can vary below prescribed bounds.
The menu of algebraic entries remains independent of the indexing types.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Covers (M : Menu) (Y : Type) [Fintype Y] [DecidableEq Y] (e : ℕ) : Prop :=
  ∀ (G : Subgroup (Rot Y)) (L : Type) (ℓ : Y → L),
    (∀ U : G, U.val.val^e = 1) →
    (∀ U : G, ∀ x y z, U.val.val x z ≠ 0 → U.val.val y z ≠ 0 → ℓ x = ℓ y) →
    ∃ V : Rot Y, Preserves ℓ V.val ∧
      ∀ U : G, ∀ x y, (V.val * U.val.val * V.valᴴ) x y ∈ M.values

theorem Covers.transfer {M : Menu} {e : ℕ} (h : Covers M Y e) (k : X ≃ Y) : Covers M X e := by
  intro G L ℓ hg hl
  let H := G.map (rotate k)
  have ht (U : H) : U.val.val^e = 1 := by
    obtain ⟨V,hV,r⟩ := U.property
    rw [← r]
    let f := Matrix.reindexAlgEquiv ℂ ℂ k
    change f V.val ^ e = 1
    rw [← map_pow,show V.val^e = 1 from hg ⟨V,hV⟩,map_one]
  have hm (U : H) (x y z : Y) (u : U.val.val x z ≠ 0) (v : U.val.val y z ≠ 0) :
      ℓ (k.symm x) = ℓ (k.symm y) := by
    obtain ⟨V,hV,r⟩ := U.property
    rw [← r] at u v
    exact hl ⟨V,hV⟩ _ _ (k.symm z) u v
  obtain ⟨V,hV,w⟩ := h H L (ℓ ∘ k.symm) ht hm
  refine ⟨rotate k.symm V,fun x y e => hV (k x) (k y) (by simpa using e),fun U x y => ?_⟩
  have ww := w ⟨rotate k U.val,⟨U.val,U.property,rfl⟩⟩ (k x) (k y)
  change (V.val.submatrix k k * U.val.val * (V.val.submatrix k k)ᴴ) x y ∈ M.values
  have r : U.val.val = ((rotate k U.val).val).submatrix k k := by
    ext a b
    change U.val.val a b = U.val.val (k.symm (k a)) (k.symm (k b))
    simp
  rw [r,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  exact ww

theorem uniform (d N : ℕ) :
    ∃ M : Menu, ∀ (X : Type) [Fintype X] [DecidableEq X] (e : ℕ), Fintype.card X ≤ d →
      0 < e → e ≤ N → Covers M X e := by
  choose T h using fun i : Fin (d+1) × Fin N =>
    group_cover (Fin i.1.val) (Nat.succ_pos i.2.val)
  refine ⟨Menu.combine T,?_⟩
  intro X _ _ e hd he hn
  let i : Fin (d+1) × Fin N := (⟨Fintype.card X,by omega⟩,⟨e-1,by omega⟩)
  have hx : Covers (T i) (Fin (Fintype.card X)) e := by
    have k := h i
    rw [show i.2.val.succ = e by dsimp [i]; omega] at k
    exact k
  intro G L ℓ hg hl
  obtain ⟨V,hV,w⟩ := hx.transfer (Fintype.equivFin X) G L ℓ hg hl
  exact ⟨V,hV,fun U x y => Menu.include T i (w U x y)⟩

end FiniteForm

end Holant.Pauli

