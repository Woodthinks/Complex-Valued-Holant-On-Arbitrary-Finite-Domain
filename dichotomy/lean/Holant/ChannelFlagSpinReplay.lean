import Holant.ChannelFlagGridParts
import Holant.ChannelFlagActual

/-!
# From a complex selection to a replayable coordinate grid

Sectors and individual position exchanges are selected on the initial
ket. A paired change of coordinates and independent changes inside its
slots identify their images on the integral chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp
open Matrix Pauli Cook.Directed Controlled Controlled.Axes
open scoped Classical Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]
    {J : Type} [Fintype J] {E : J → Channel.Op D}

structure PlacementGrid (L : Slot.Grid E) (U : Matrix D D ℂ) (p : D → D) where
  loc : (Σ j,Word (L.T j)) ↪ D
  mark : ∀ j i,L.T j i → D
  spare : D
  free : ∀ d,d ∉ Set.range loc → p d = spare
  fits : ∀ j, PartialGrid.Aligned (PartialGrid.slot loc j) (U * L.V j)
  covers : ∀ j (x y : Word (L.T j)), (∀ i,mark j i (x i) = mark j i (y i)) →
    p (PartialGrid.slot loc j x) = p (PartialGrid.slot loc j y)
  flags : ∀ j, Additive (PartialGrid.slot loc j) p (mark j)

namespace PlacementGrid

variable {L : Slot.Grid E} {U : Matrix D D ℂ} {p : D → D} (B : PlacementGrid L U p)

def data : Format D := PartialGrid.format B.loc B.mark B.spare

theorem refined : B.data.Refines p :=
  PartialGrid.refines B.loc B.mark B.spare B.free B.covers

theorem marked : Marked B.data p :=
  PartialGrid.marked B.loc B.mark B.spare B.flags

end PlacementGrid

namespace Spin

variable {C V k H : Type} {I : V → Type} [Field k]
    [Fintype H] [DecidableEq H] [Nonempty D] [Fintype V] [DecidableEq V]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {G : Cook.Directed.Bundle H} {S : Set (Gate G D)}
    {N : Sites S I (fun _ => D)} {W : N.Selection}
    {v : Descent.Place k} {p : C → D → D}
    {pin : (Σ u,I u) ≃ C × Bool} {f z : Physical.Input ℂ D I}
    {U : (Σ u,I u) → Matrix D D ℂ} {n : ℕ} {Z : Set ℂ}

abbrev PlacementData (W : N.Selection) (pin : (Σ u,I u) ≃ C × Bool)
    (U : (Σ u,I u) → Matrix D D ℂ) (p : C → D → D) :=
  ∀ c : C, PlacementGrid (W.item (pin.symm (c,false))).L (U (pin.symm (c,false))) (p c)

theorem certifies (B : PlacementData W pin U p)
    (hw : W.ReplayedAt (N.observers f n Z (position D)) (position D) f)
    (hs : ∀ q,pin (N.σ q) = ((pin q).1,!(pin q).2))
    (hr : ∀ q,N.e q = Equiv.refl D)
    (hz : Spectra.Good (Good v) (Mass.scan n Z))
    (hu : ∀ q,(U q)ᴴ * U q = 1)
    (hd : ∀ a b,pin b = ((pin a).1,!(pin a).2) → U b = (U a)ᴴᵀ)
    (he : ∀ w,M U w *ᵥ f w = z w) :
    Certifies pin v (fun c => (B c).data) z := by
  cases Subsingleton.elim (fun a b : V => Classical.propDecidable (a = b)) ‹DecidableEq V›
  intro A ha c
  let q := pin.symm (c,false)
  have hr' := readable (pure hu) ha he (opposite hu hd)
  obtain ⟨hp,hg⟩ := hw.readable hs hr hz hr' q
  obtain ⟨h₁,h₂⟩ := read_grid hu (L := (W.item q).L) q
    (W.item q).panel.sectors hp (fun i => hg {i})
  apply PartialGrid.display_aligned _ _ _ _ (ha.full _) (B c).fits h₁ h₂
  exact fun T hT => (ha.retained _ T hT).2

end Spin
end Holant.Channel.Filtration.ReplayOp
