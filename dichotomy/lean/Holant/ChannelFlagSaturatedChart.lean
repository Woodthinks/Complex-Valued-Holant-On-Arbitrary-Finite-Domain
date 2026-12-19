import Holant.ChannelFlagWitness
import Holant.ChannelFlagSaturatedRead
import Holant.ChannelFlagSaturatedAct

/-! Replay of the final chart from scans carried out before the phase choice. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Holant.Many.Restart.ChartEntry

open Matrix Finset Pauli Cook.Directed Gauge
open Channel.Filtration Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input kind)
open Descent
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] {v : Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
    {d : Data v pin X} {p b : ℕ} {M : Finset ℂ} (m : ChartEntry d p b M)


variable {S : d.sites.Selection}

theorem reports_saturated (B : m.Plans S)
    (w t : ∀ u, Channel.Filtration.Local.Directions (m.r.localDirections u))
    {n : ℕ} {Z : Set ℂ}
    (hr : S.Scanned (d.sites.observers (fun u => m.r.expanded (w u)) n Z
      (ReplayOp.position D)) (ReplayOp.position D))
    (hz : Spectra.Good (Good v) (Mass.scan n Z))
    (a : Input ℂ D I)
    (hg : ∀ u l,Good v (a u l) ∧ Good v (star (a u l)))
    (he : ∀ u x, Local.act pin m.u (d.sites.pad (m.r.coordinatesAt w t)) u x =
      a u (kind pin (m.r.refined pin) u x) * complexify v m.h u x) :
    Reports pin (m.r.refined pin) v (fun c => (B c).data) (complexify v m.h) := by
  obtain ⟨U,hu,hd,hcols,hx⟩ := m.r.spin_chart pin w t rfl (fun _ => rfl) m.u m.unitary
  let B' : Spin.PlacementData S pin (m.r.varying U 0) (m.r.refined pin) := fun c =>
    { B c with
      fits := fun j => by
        rw [m.r.varying_zero,← m.columns_eq hcols _ (S.item _) j]
        exact (B c).fits j }
  refine ⟨_,Tint.of_units a hg he,?_⟩
  refine Spin.certifies_saturated (U := m.r.varying U) 0 B' hr
    (fun q => Local.apply_other pin q) (fun _ => rfl) hz (m.r.varying_iso U hu) ?_ ?_
  · intro a b e z
    have hb : b = d.sites.σ a := pin.injective (e.trans (Local.apply_other pin a).symm)
    subst b
    exact m.r.varying_dual U (fun _ => rfl) a (hd a _ e) z
  intro u i z
  rw [← hx u]
  exact m.r.varying_shift U (t u) (w u) i z

end Holant.Many.Restart.ChartEntry
