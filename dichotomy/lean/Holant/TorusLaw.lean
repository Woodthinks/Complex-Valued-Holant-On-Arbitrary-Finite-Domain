import Holant.TorusInvariant

/-! Logarithmic response and conditional stability for a labeled site. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus
variable {D : Type} {Q : ∀ i, Rot (K i)}

variable {L : Choice R g} (H : L.Frames Q) (h : Tiltable R Q g)
    {a : ∀ i, K i → D} (ha : ∀ i, Weight.Names (toral (R i) (Q i)) (a i))

include H h ha
theorem response (i : I) (u : Rows Q g → ℝ) (hu : u ∈ values R Q g) :
    Weight.Pattern.response (a i ∘ letter Q g i) (prob Q g) u ∈
      Weight.onLabels (toral (R i) (Q i)) (a i) := by
  obtain ⟨f,c,hc,hf,he,ht⟩ := tilted h u hu
  have hr : Represents Q g f (Weight.tilt (prob Q g) u) c := ⟨hc,he,ht⟩
  obtain ⟨p,hp,hp'⟩ := (represents_self (g := g)).weight H L.site i
  obtain ⟨q,hq,hq'⟩ := hr.weight H hf i
  simp only [one_mul] at hp'
  apply (ha i).response _ _ _ p q hc hp' hq'
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hq hp)
    (const_toral (L.site.one_mem i) (L.site.mul i) (Q i) _)

theorem stable [Fintype D] (u : Rows Q g → ℝ) (hu : u ∈ values R Q g) :
    Weight.Invariant (fun i => a i ∘ letter Q g i) (Weight.tilt (prob Q g) u) (atSlot R Q g) := by
  obtain ⟨f,c,hc,hf,he,ht⟩ := tilted h u hu
  have hr : Represents Q g f (Weight.tilt (prob Q g) u) c := ⟨hc,he,ht⟩
  exact invariant H hr hf (Weight.tilt_pos positive u) ha

end Torus
end Holant.Pauli.Change
