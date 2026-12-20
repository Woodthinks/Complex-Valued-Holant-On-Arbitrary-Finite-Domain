import Holant.ClassicalResidueRestriction

/-! A zero-one test over the restricted order gives the same
predicate after re-embedding into the original residue field. -/
set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum.Family
open scoped Classical

variable {A K L : Type} [CommRing A] [Field K] [Field L]
  (ρ : A →+* L) (j : K →+* L)
  {σ I : Type} {D : σ → Type} [∀ a,Fintype (D a)] {s : I → σ}
  (C : Family D) (φ : A →+* ℂ)

theorem realizes_extend {T : Set (Tuple D s)}
    (h : (C.integral (φ.comp (residueDomain ρ j).subtype)).Realizes (residueRestrict ρ j) s T) :
    (C.integral φ).Realizes ρ s T := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun x => (g x).val,hg,fun x => ?_⟩
  rw [← map_residueRestrict ρ j (g x),he]
  split <;> simp

end Holant.ClassicalSum.Family
