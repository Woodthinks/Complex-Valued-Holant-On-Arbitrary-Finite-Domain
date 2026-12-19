import Holant.ClassicalToralMatch
import Holant.ChannelFlagPairReduction

/-! Restriction of a normalized pure pair to any occupied pair of mark classes. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Toral
open Matrix Channel Channel.Filtration
open scoped MatrixOrder ComplexOrder Classical

variable {X Y D U V : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {u : X → D} {v : Y → D} {M : Matrix X Y ℂ}
  {s t : D} (e : U ≃ {x // u x = s}) (g : V ≃ {y // v y = t})

abbrev restrictPair (M : Matrix X Y ℂ) : Matrix U V ℂ :=
  M.submatrix (fun i => (e i).val) (fun j => (g j).val)

theorem Proportional.restrict (hp : Proportional M) (hm : Matches u v M)
    (x : U) (y : V) (hn : restrictPair e g M x y ≠ 0) :
    Proportional (restrictPair e g M) := by
  obtain ⟨c,hc,hl,hr⟩ := hp
  have hi : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  have hj : Function.Injective (fun j => (g j).val) := Subtype.val_injective.comp g.injective
  refine ⟨c,hc,?_,?_⟩
  · ext i j
    have h := congrFun (congrFun hl (e i).val) (e j).val
    simp only [Matrix.smul_apply,Matrix.one_apply,hi.eq_iff] at h
    rw [Matrix.smul_apply,Matrix.one_apply,← h]
    refine Fintype.sum_of_injective _ hj _ _ ?_ (fun _ => rfl)
    intro z hz
    apply mul_eq_zero_of_left
    by_contra hn'
    have hzt := ((hm _ _ _ _ hn' hn).mp ((e i).property.trans (e x).property.symm)).trans
      (g y).property
    exact hz ⟨g.symm ⟨z,hzt⟩,congrArg Subtype.val (g.apply_symm_apply ⟨z,hzt⟩)⟩
  ext i j
  have h := congrFun (congrFun hr (g i).val) (g j).val
  simp only [Matrix.smul_apply,Matrix.one_apply,hj.eq_iff] at h
  rw [Matrix.smul_apply,Matrix.one_apply,← h]
  refine Fintype.sum_of_injective _ hi _ _ ?_ (fun _ => rfl)
  intro z hz
  apply mul_eq_zero_of_right
  by_contra hn'
  have hzs := ((hm _ _ _ _ hn' hn).mpr ((g j).property.trans (g y).property.symm)).trans
    (e x).property
  exact hz ⟨e.symm ⟨z,hzs⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hzs⟩)⟩

theorem Proportional.pair (hp : Proportional M) :
    ∃ A B : Link.Map ℂ X Y,A.val = Mᵀ ∧ B.val = Mᴴ ∧ Link.DualPair A B := by
  obtain ⟨c,hc,hl,hr⟩ := hp
  have hf := hc.ne'
  have h₁ : Mᵀ * (c⁻¹ • Mᴴᵀ) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.transpose_mul,hr,Matrix.transpose_smul,
      Matrix.transpose_one,inv_smul_smul₀ hf]
  have h₂ : (c⁻¹ • Mᴴᵀ) * Mᵀ = 1 := by
    rw [Matrix.smul_mul, ← Matrix.transpose_mul,hl,Matrix.transpose_smul,
      Matrix.transpose_one,inv_smul_smul₀ hf]
  have h₃ : Mᴴ * (c⁻¹ • M) = 1 := by rw [Matrix.mul_smul,hr,inv_smul_smul₀ hf]
  have h₄ : (c⁻¹ • M) * Mᴴ = 1 := by rw [Matrix.smul_mul,hl,inv_smul_smul₀ hf]
  exact ⟨⟨Mᵀ,_,h₁,h₂⟩,⟨Mᴴ,_,h₃,h₄⟩,rfl,rfl,c,(smul_inv_smul₀ hf Mᴴᵀ).symm⟩

end Holant.Pauli.Slot.Toral
