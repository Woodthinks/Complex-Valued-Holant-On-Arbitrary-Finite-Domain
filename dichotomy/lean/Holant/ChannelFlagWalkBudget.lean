import Holant.ChannelFlagWalkLeap

/-! An ambient projective period on alternating walks gives a characteristic
threshold for the simultaneous splitting of every unregistered component. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Controlled
open scoped Classical

theorem carrier_size {D C : Type} [Fintype D] [DecidableEq D] (E : C → Format D) (j : Site E) :
    Fintype.card (Carrier E j) ≤ Fintype.card D := by
  rcases j with ⟨c,b,i,s⟩
  let w : ∀ j,(E c).X b j := fun j => Classical.arbitrary _
  let r : (E c).X b i → D := fun x => (E c).cover ⟨b,Function.update w i x⟩
  have hi : Function.Injective r := by
    intro x y h
    have eq := eq_of_heq (Sigma.mk.inj ((E c).cover.injective h)).2
    exact Function.update_injective w i eq
  exact Fintype.card_le_of_injective (fun x => r x.val) (hi.comp Subtype.val_injective)

end Holant.Channel.Filtration.Physical

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

namespace Plan.Viewed
open Slot.Array
open Channel.Filtration.Physical (Site Input)
open Link
variable {P : Plan pin A F} (B : P.Viewed)
variable (H : Holant.Pauli.Physical S)


variable {x y z : W.Point} {T : Matrix (SpaceAt x) (SpaceAt y) ℂ}

open Holant.Channel.Filtration.Physical (combined)
open Change.CutProfile

namespace Source
variable {B} {f g : Input ℂ D I} (d : B.Source f g)
  (v : V) (p : Branch F f v) (i : W.Positions v)

variable (hal : Aligned N.sides pin) (ho : W.Opposite F)
  (hr : W.Recurrent f) {n : ℕ} (hp : W.Period f n) (hn : 0 < n)

include hal ho hr hp in
theorem signed_budget : Link.SignedBudget (Link.Form.Occurs d.forms) (Link.Form.Seeds d.forms)
    (Compressed.bound (Fintype.card D) hn) :=
  (d.steps hal ho hr hp hn).budget (B.name_injective d.physical)
    (B.frame_iso d.physical) hp hn (Channel.Filtration.Physical.carrier_size (formats P d.physical))

include hal ho hr hp in
theorem budget :
    Link.Form.Budget (Channel.Filtration.Physical.combined pin (formats P d.physical) d.surveys)
      (Compressed.bound (Fintype.card D) hn) :=
  Or.inr (d.signed_budget hal ho hr hp hn)

end Source

end Plan.Viewed
end Holant.Pauli.Sites.Selection
