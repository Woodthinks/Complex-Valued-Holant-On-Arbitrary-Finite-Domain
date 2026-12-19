import Holant.MachineMatrixUnits
import Holant.MachineFrame
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Matrix units yield an actual tensor-product frame on each simple
block over the field of their entries. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Pieces
open Matrix Finset
open scoped Kronecker

variable {I X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {D : ∀ i, B i → B i → Matrix X X K} {m : I → ℕ}

private def anchorAction (h : Pieces D m) (i : I) (b a : B i) :
    (X → K) →ₗ[K] (D i b b).mulVecLin.range :=
  (D i b a).mulVecLin.codRestrict _ fun x => by
    refine ⟨(D i b a).mulVecLin x,?_⟩
    change D i b b *ᵥ (D i b a *ᵥ x) = D i b a *ᵥ x
    rw [mulVec_mulVec, h.unit, ite_eq_left rfl]

/-- Choose coordinates only in the image of one diagonal unit. All
coordinates of the other units then follow from their multiplication. -/
theorem tensor_frame (h : Pieces D m) (i : I) (a₀ : B i) :
    ∃ (U : Matrix X (B i × Fin (D i a₀ a₀).rank) K)
      (V : Matrix (B i × Fin (D i a₀ a₀).rank) X K),
      Frame (block D i) (fun t : B i × B i => D i t.1 t.2) U V
        (fun t => Matrix.single t.1 t.2 1) := by
  classical
  let E := (D i a₀ a₀).mulVecLin.range
  let κ := Fin (D i a₀ a₀).rank
  let b : Module.Basis κ K E := Module.finBasis K E
  let U : Matrix X (B i × κ) K :=
    Matrix.of fun j t => (D i t.1 a₀ *ᵥ (b t.2).val) j
  let v : (X → K) →ₗ[K] (B i × κ → K) :=
    { toFun := fun x t => b.equivFun (anchorAction h i a₀ t.1 x) t.2
      map_add' := fun x y => by
        funext t
        change b.equivFun (anchorAction h i a₀ t.1 (x + y)) t.2 = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun a x => by
        funext t
        change b.equivFun (anchorAction h i a₀ t.1 (a • x)) t.2 = _
        rw [map_smul, map_smul]
        rfl }
  let V := v.toMatrix'
  have vread (x : X → K) (t : B i × κ) :
      (V *ᵥ x) t = b.equivFun (anchorAction h i a₀ t.1 x) t.2 := by
    change (V.toLin' x) t = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have fixed (x : E) : D i a₀ a₀ *ᵥ x.val = x.val := by
    obtain ⟨y,hy⟩ := x.property
    change D i a₀ a₀ *ᵥ y = x.val at hy
    rw [← hy, mulVec_mulVec, h.unit, ite_eq_left rfl]
  have col (a : B i) (s : κ) : U.col (a,s) = D i a a₀ *ᵥ (b s).val := rfl
  have uread (z : B i × κ → K) :
      U *ᵥ z = ∑ a, D i a a₀ *ᵥ (b.equivFun.symm (fun n => z (a,n))).val := by
    have expand (a : B i) :
        (b.equivFun.symm (fun n => z (a,n))).val = ∑ n, z (a,n) • (b n).val := by
      have hb := b.sum_equivFun (b.equivFun.symm (fun n => z (a,n)))
      rw [LinearEquiv.apply_symm_apply] at hb
      exact (congrArg E.subtype hb).symm.trans (by rw [map_sum]; simp only [map_smul]; rfl)
    simp_rw [expand, ← Matrix.mulVecLin_apply, map_sum, map_smul, Matrix.mulVecLin_apply]
    funext j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, U, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun a _ => sum_congr rfl fun n _ => mul_comm _ _
  refine ⟨U,V,⟨?_,?_,?_⟩⟩
  · apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec, uread]
    have eq (a : B i) :
        b.equivFun.symm (fun n => (V *ᵥ x) (a,n)) = anchorAction h i a₀ a x := by
      simp only [vread]
      rw [LinearEquiv.symm_apply_apply]
    simp only [eq]
    change (∑ a, D i a a₀ *ᵥ (D i a₀ a *ᵥ x)) = (block D i) *ᵥ x
    simp only [Matrix.mulVec_mulVec, h.unit, ite_true]
    rw [block, Matrix.sum_mulVec]
  · ext t s
    rcases t with ⟨a,j⟩
    rcases s with ⟨c,n⟩
    change (V *ᵥ U.col (c,n)) (a,j) = _
    rw [col, vread, Matrix.one_apply]
    have eq : anchorAction h i a₀ a (D i c a₀ *ᵥ (b n).val) =
        if a = c then b n else 0 := by
      apply Subtype.ext
      change D i a₀ a *ᵥ (D i c a₀ *ᵥ (b n).val) = _
      rw [mulVec_mulVec, h.unit]
      by_cases ha : a = c <;> simp [ha, fixed]
    rw [eq]
    by_cases ha : a = c <;> by_cases hj : j = n <;>
      simp [ha, hj, Module.Basis.equivFun_apply, Prod.mk.injEq, eq_comm]
  · rintro ⟨a,c⟩
    ext t s
    rcases t with ⟨r,j⟩
    rcases s with ⟨q,n⟩
    rw [Matrix.mul_assoc]
    change (V *ᵥ (D i a c * U).col (q,n)) (r,j) = _
    have cu : (D i a c * U).col (q,n) = if c = q then U.col (a,n) else 0 := by
      change D i a c *ᵥ U.col (q,n) = _
      rw [col, mulVec_mulVec, h.unit]
      by_cases hc : c = q <;> simp [hc, col]
    rw [cu]
    by_cases hc : c = q
    · subst q
      rw [ite_eq_left rfl]
      rw [col, vread]
      have eq : anchorAction h i a₀ r (D i a a₀ *ᵥ (b n).val) =
          if r = a then b n else 0 := by
        apply Subtype.ext
        change D i a₀ r *ᵥ (D i a a₀ *ᵥ (b n).val) = _
        rw [mulVec_mulVec, h.unit]
        by_cases hr : r = a <;> simp [hr, fixed]
      rw [eq]
      by_cases hr : r = a
      · subst r
        by_cases hj : j = n <;> simp [hj, eq_comm]
      · simp [hr, Ne.symm hr]
    · simp [hc]

end Holant.Oracle.Chart.Pieces
