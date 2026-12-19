import Holant.ChannelFlagPortFrames

/-! The two ordinal presentations of a physical port agree after reversing its orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Profile
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

theorem record_dual {t : N.Sources} {W : N.Profile t.val}
    {A : W.Diagonal r} {F : W.Frames} {R : N.Profile (N.σ t.val)}
    {B : R.Diagonal r} {H : R.Frames} (he : N.e t.val = Equiv.refl D)
    (hw : R = W.reverse (t := t)) (ha : HEq B (A.reverse (t := t)))
    (hf : HEq H (reverseSlots (t := t) F)) (U : Op D) (s : Bool) :
    record B H Uᴴᵀ (!s) = record A F U s := by
  subst R
  rw [eq_of_heq ha,eq_of_heq hf]
  exact reverse_record F A he U s

end Holant.Pauli.Sites.Profile

namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Holant.Pauli.Torus
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

def portAt (A : W.Diagonal r) (F : W.Slots) (pin : (Σ s,I s) ≃ C × Bool)
    (U : (Σ s,I s) → Op D) (q : Σ s,I s) :=
  Profile.record (A q) (F q) (U q) (pin q).2

variable (h : Aligned N.sides pin) (hd : W.Dual r A) (hf : W.Opposite F)
  (he : ∀ q,N.e q = Equiv.refl D) {U : (Σ s,I s) → Op D}
  (hu : ∀ q q',pin q' = ((pin q).1,!(pin q).2) → U q' = (U q)ᴴᵀ)

include h hd hf he hu in
theorem portAt_head (s : Σ w,I w) :
    portAt A F pin U (headAt pin (pin s).1) = portAt A F pin U s := by
  refine Eq.mpr (h.at_port (fun q => portAt A F pin U q = portAt A F pin U s) ?_ s) rfl
  intro t
  apply congrArg (· = portAt A F pin U s)
  have ht : pin (N.σ t.val) = ((pin t.val).1,!(pin t.val).2) := h t
  change portAt A F pin U (N.σ t.val) = portAt A F pin U t.val
  rw [portAt,portAt,hu _ _ ht,ht]
  exact Profile.record_dual (he _) (W.dual t) (hd t) (hf t) _ _

end Holant.Pauli.Sites.Selection
