import Holant.ChannelFlagSaturatedObserver
import Holant.ChannelFlagSpinReplay
import Holant.ClassicalScanAt

/-! Replaying at the chosen frame while saturating tests by local phase actions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.Spin
open Matrix Finset Controlled Pauli Cook.Directed
open scoped Classical Kronecker

variable {C D V k Z : Type} {I : V → Type} [Field k]
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {A : Replay.Audience (Σ u,I u) D} {v : Descent.Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {f h : Physical.Input ℂ D I}


variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty D]
  {G : Cook.Directed.Bundle H} {S : Set (Gate G D)}
  {N : Sites S I (fun _ => D)} {W : N.Selection} {p : C → D → D}
  {n : ℕ} {L : Set ℂ} {U : Z → (Σ u,I u) → Matrix D D ℂ}

theorem certifies_saturated (z₀ : Z) (B : PlacementData W pin (U z₀) p)
    (hw : W.Scanned (N.observers f n L (position D)) (position D))
    (hs : ∀ q,pin (N.σ q) = ((pin q).1,!(pin q).2))
    (hr : ∀ q,N.e q = Equiv.refl D)
    (hz : Spectra.Good (Good v) (Mass.scan n L))
    (hu : ∀ z q,(U z q)ᴴ * U z q = 1)
    (hd : ∀ a b,pin b = ((pin a).1,!(pin a).2) → ∀ z,∃ t,U z b = (U t a)ᴴᵀ)
    (hx : ∀ u (i : I u) z,∃ t,U t ⟨u,i⟩ = U z ⟨u,i⟩ ∧
      ∃ c : ℂ,star c * c = 1 ∧ M (U t) u *ᵥ f u = c • h u) :
    Certifies pin v (fun c => (B c).data) h := by
  cases Subsingleton.elim (fun a b : V => Classical.propDecidable (a = b)) ‹DecidableEq V›
  intro A ha c
  let q := pin.symm (c,false)
  have test := readable_saturated (f:=f) (fun z => pure (hu z)) ha
    (fun u i z => by
      obtain ⟨t,ht,r⟩ := hx u i z
      exact ⟨t,View.ext (fun x y => congrFun (congrFun ht x) y) (fun _ => rfl),r⟩)
    (fun a b he z => by
      obtain ⟨t,ht⟩ := hd a b he z
      exact ⟨t,View.ext (fun x y => congrFun (congrFun ht x) y)
        (fun _ => (neg_zero : -(0 : ℝ) = 0).symm)⟩)
  obtain ⟨hp,hg⟩ := hw.readable hs hr hz test q
  obtain ⟨h₁,h₂⟩ := read_grid (hu z₀) (L := (W.item q).L) q
    (W.item q).panel.sectors (fun j => reads_one _ (hp j) z₀)
    (fun i => reads_two _ (hg {i}) z₀)
  apply PartialGrid.display_aligned _ _ _ _ (ha.full _) (B c).fits h₁ h₂
  exact fun T hT => (ha.retained _ T hT).2

end Holant.Channel.Filtration.ReplayOp.Spin
