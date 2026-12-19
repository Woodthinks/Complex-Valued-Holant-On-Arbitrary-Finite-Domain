import Holant.ClassicalTravel

/-! A pair can be entered at either endpoint. Reversing its traversal transposes
the actual matrix without changing the remaining factor. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Gauge Bundle
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
    {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
    {i j : I} {f : Config D → ℂ}

theorem Paired.reverse_step (Q : Paired f i j) : ∃ P : Paired f j i,P.W = Q.Wᵀ := by
  have hi : IsUnit (Q.Wᵀ.submatrix (Equiv.refl _) Q.align.symm) := by
    let z := Matrix.reindexAlgEquiv ℂ ℂ Q.align
    have h : IsUnit (z ((Q.W.submatrix (Equiv.refl _) Q.align)ᵀ)) :=
      ((Matrix.isUnit_transpose _).mpr Q.inv).map z
    have e : z ((Q.W.submatrix (Equiv.refl _) Q.align)ᵀ) =
        Q.Wᵀ.submatrix (Equiv.refl _) Q.align.symm := by
      ext x y
      change Q.W (Q.align.symm y) (Q.align (Q.align.symm x)) = _
      rw [Equiv.apply_symm_apply]
      rfl
    exact e ▸ h
  obtain ⟨v,hv,hm⟩ : ∃ v : Slice D ({j,i}ᶜ) → ℂ,
      (∀ a,f a = Q.W (a i) (a j) * v ((view D ({j,i}ᶜ)).read a)) ∧
      (∑ z,v z * star (v z)) ≠ 0 := by
    rw [Finset.pair_comm]
    exact ⟨Q.v,Q.value,Q.mass⟩
  exact ⟨⟨Q.distinct.symm,Q.align.symm,Q.Wᵀ,hi,v,hv,hm⟩,rfl⟩

end Holant.Pauli.Change
