import Holant.ChannelFlagReducedPaths
import Holant.ChannelFlagSignedDoubled

/-! Specialization of doubled links, including the contragredient direction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {J K : Type} [Field K] {X : J → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]


variable {L O : Type} [Field L] [CommRing O] {φ : O →+* L} {ρ : O →+* K}
    {D : Links L X} {P : Links K X} {Seed Goal : J → Prop}

theorem Specializes.dual {Y Z : Type} [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {A : Map L Y Z} {B : Map K Y Z}
    (h : Specializes φ ρ A B) : Specializes φ ρ A.dual B.dual :=
  ⟨h.back.transpose,h.val.transpose⟩

theorem Retains.doubled_lifts (h : Retains φ ρ D Seed P Goal) :
    Lifts φ ρ (doubled D Seed) (doubled P Goal) := by
  rintro i j B ⟨hb,h₁|h₂⟩
  · obtain ⟨A,ha,hB⟩ := h.up _ _ _ _ _ h₁
    exact ⟨A,⟨fun t => hb (h.tether t),.inl ha⟩,hB⟩
  obtain ⟨A,ha,hB⟩ := h.up _ _ _ _ _ h₂
  exact ⟨A.dual,⟨fun t => hb (h.tether t),.inr ha⟩,hB.dual⟩

theorem Retains.signed (h : Retains φ ρ D Seed P Goal)
    (hφ : Function.Injective φ) {n : ℕ} (hb : SignedBudget D Seed n) :
    SignedBudget P Goal n :=
  ⟨hb.1,h.doubled_lifts.limited hφ hb.2⟩

end Holant.Channel.Filtration.Link
