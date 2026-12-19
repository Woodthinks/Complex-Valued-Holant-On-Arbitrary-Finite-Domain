import Holant.CartanWires

/-! Converting between the two orientations used for a network. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Torus
open Holant.Cartan.Network
open scoped Classical
variable {V C J : Type} {I : V → Type} {s : J ⊕ J ≃ (Σ v,I v)}
    {pin : (Σ v,I v) ≃ C × Bool}

def Aligned (s : J ⊕ J ≃ (Σ v,I v)) (pin : (Σ v,I v) ≃ C × Bool) : Prop :=
  ∀ j, pin (dst s j) = ((pin (src s j)).1, !(pin (src s j)).2)

theorem Aligned.related (h : Aligned s pin) {X : Type} (f : (Σ v,I v) → X)
    (he : ∀ j, f (dst s j) = f (src s j)) (c : C) :
    f (pin.symm (c,false)) = f (pin.symm (c,true)) := by
  obtain ⟨t,ht⟩ := s.surjective (pin.symm (c,false))
  cases t with
  | inl j =>
    change src s j = _ at ht
    have hu : dst s j = pin.symm (c,true) := by
      apply pin.injective
      rw [h j,ht,pin.apply_symm_apply,pin.apply_symm_apply]
      rfl
    rw [← ht,← hu,he]
  | inr j =>
    change dst s j = _ at ht
    have hu : src s j = pin.symm (c,true) := by
      have hp := h j
      rw [ht,pin.apply_symm_apply] at hp
      apply pin.injective
      rw [pin.apply_symm_apply]
      have hx := congrArg Prod.fst hp.symm
      exact Prod.ext hx
        (by simpa using congrArg Prod.snd hp.symm)
    rw [← ht,← hu,he]

theorem Aligned.at_port (h : Aligned s pin) {X : Type} (f : (Σ v,I v) → X)
    (he : ∀ j, f (dst s j) = f (src s j)) (p : Σ v,I v) :
    f (pin.symm ((pin p).1,false)) = f p := by
  obtain ⟨⟨c,b⟩,rfl⟩ := pin.symm.surjective p
  rw [pin.apply_symm_apply]
  cases b
  · rfl
  exact h.related f he c

end Holant.Pauli.Torus
