import Holant.ClassicalRelations

/-! The support of a reduced entry is a table of the same family.
The residue field may be infinite. The nonzero indicator is a
multiplicative specialization of the coefficient ring itself. -/
set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum.Family
open scoped Classical

variable {σ I A L : Type} {D : σ → Type} [∀ t,Fintype (D t)] [Fintype I]
  [CommRing A] [Field L] {s : I → σ} (C : Family D) (φ : A →+* ℂ) (ρ : A →+* L)

private def residueMask : A →*₀ ℂ where
  toFun a := if ρ a = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : ρ a = 0 <;> by_cases hb : ρ b = 0 <;> simp [map_mul,ha,hb]

theorem residue_indicator (hφ : Function.Injective φ)
    {f : Tuple D s → A} (hf : (C.integral φ).has s f) :
    (C.integral φ).Realizes ρ s {x | ρ (f x) ≠ 0} := by
  let g (x : Tuple D s) : A := if ρ (f x) = 0 then 0 else 1
  have lift : φ ∘ g = residueMask ρ ∘ f := by
    funext x
    change φ (if ρ (f x) = 0 then 0 else 1) = if ρ (f x) = 0 then 0 else 1
    split <;> simp
  refine ⟨g,?_,fun x => ?_⟩
  · change C.has s (φ ∘ g)
    rw [lift]
    exact C.cone hf (powerClosure_of_multiplicative φ hφ f (residueMask ρ))
  · by_cases h : ρ (f x) = 0 <;> simp [g,h]

theorem realizes_of_residue (hφ : Function.Injective φ)
    {f : Tuple D s → L} (hf : C.residue φ ρ s f) :
    (C.integral φ).Realizes ρ s {x | f x ≠ 0} := by
  obtain ⟨g,hg,rfl⟩ := hf
  exact C.residue_indicator φ ρ hφ hg

omit [Fintype I] in
theorem residue_of_realizes {S : Set (Tuple D s)}
    (h : (C.integral φ).Realizes ρ s S) :
    C.residue φ ρ s (fun x => if x ∈ S then 1 else 0) := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨f,hf,funext fun x => (eq x).symm⟩

end Holant.ClassicalSum.Family
