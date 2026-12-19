import Holant.ClassicalPinned
import Holant.ClassicalPass

/-! Existing integral support and value witnesses remain available
when their classical family is extended by fixed labels. -/

set_option autoImplicit false

namespace Holant.ClassicalSum.Family

open Holant.Transitions

attribute [local instance] tupleSort Family.tupleEq

variable {σ I K A : Type} {D : σ → Type} [∀ t, Fintype (D t)] [Fintype I]
  [CommRing A] [Field K] [∀ t, DecidableEq (D t)] {s : I → σ}
  (C : Family D) (φ : A →+* ℂ) (ρ : A →+* K)

omit [∀ t, DecidableEq (D t)] in
theorem integral_in_withPins {f : Tuple D s → A} (h : (C.integral φ).has s f) :
    (C.withPins.family.integral φ).has s f :=
  C.has_in_withPins h

omit [∀ t, DecidableEq (D t)] in
theorem realizes_in_withPins {S : Set (Tuple D s)} (h : (C.integral φ).Realizes ρ s S) :
    (C.withPins.family.integral φ).Realizes ρ s S := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,C.integral_in_withPins φ hf,he⟩

omit [∀ t, DecidableEq (D t)] in
theorem residue_in_withPins {f : Tuple D s → K} (h : C.residue φ ρ s f) :
    C.withPins.family.residue φ ρ s f := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,C.integral_in_withPins φ ha,he⟩

omit [∀ t, DecidableEq (D t)] in
theorem valid_in_withPins {c : Constraint (D ∘ s)} (h : C.Valid φ ρ s c) :
    C.withPins.family.Valid φ ρ s c :=
  ⟨h.1,C.realizes_in_withPins φ ρ h.2⟩

end Holant.ClassicalSum.Family
