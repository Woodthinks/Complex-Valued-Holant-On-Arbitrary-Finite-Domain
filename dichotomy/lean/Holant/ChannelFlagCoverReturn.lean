import Holant.ChannelFlagCoverDeck
import Holant.ChannelFlagPack

/-!
# Descent from a regular separating cover

A filtration on the original edge spaces lifts sheetwise. A splitting
on the cover can be made independent of the sheet, so the original
tensor splits too. Only the order of the deck group must be invertible
in the residue field.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

namespace Cover

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]


variable {p : ℕ} [CharP K p] (σ : C × Bool → Γ) (hp : (Fintype.card Γ).Coprime p)

include hp in
theorem descend {f : Tensor K C D} (h : Splits (copy (regular σ) f)) :
    Splits f := by
  intro g w hs
  have h₁ := copy_safe (regular σ) hs
  rw [← copy_act] at h₁
  obtain ⟨a,ha,e⟩ := h.normalize h₁
  rw [copy_act] at e
  obtain ⟨b,hb⟩ := (solutions_family σ (act g f) w).constant hp ⟨a,ha,e⟩
  obtain ⟨⟨hf,_⟩,he⟩ := hb
  refine ⟨b,fun c => hf (1,c),reflect_fixed (regular σ) ?_⟩
  rw [← copy_act,he]
  intro x hx
  exact of_not_not (fun hn => hx (ite_eq_right hn))

variable {W : Type} {I : W → Type} [Fintype W] (pin : (Σ v, I v) ≃ C × Bool)
    (P : (Σ v : Γ × W, I v.2) ≃ (Γ × C) × Bool)

def Glued : Prop :=
  ∀ γ v i, let a := pin ⟨v,i⟩
    P ⟨(γ,v),i⟩ = ((σ a * γ,a.1),a.2)

def copied (Γ : Type) (f : Physical.Input K D I) :
    Physical.Input K D (fun v : Γ × W => I v.2) := fun v => f v.2

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [DecidableEq Γ] in
theorem copy_pack (f : Physical.Input K D I) (he : Glued σ pin P) :
    copy (regular σ) (Physical.pack pin f) = Physical.pack P (copied Γ f) := by
  funext x
  rw [copy,Physical.pack,Fintype.prod_prod_type]
  refine prod_congr rfl fun γ _ => prod_congr rfl fun v _ => congrArg (f v) ?_
  funext i
  exact congrArg x (he γ v i).symm

include hp in
theorem from_grading {labels : Γ × C → D → D}
    {f : Physical.Input K D I} (he : Glued σ pin P)
    (h : Graded labels (Physical.pack P (copied Γ f)))
    (ht : BlockSplits labels (Physical.pack P (copied Γ f))) :
    Closed (Physical.pack pin f) := by
  apply Splits.closed
  apply descend σ hp
  rw [copy_pack σ pin P f he]
  exact splits_of_graded h ht


end Cover

end Packed

end Holant.Channel.Filtration