import Holant.ChannelFlagSpinReplay
import Holant.EmpiricalSpin

/-!
# Replay on the chosen weight axes

One may specify the chart only on the occupied columns. The proof
extends these columns to a paired basis at both ends of every edge.
The additional columns do not enter any measured projection.
-/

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

def columns (q : Σ w,I w) :=
  Sites.matrixAtPort pin m.u q * d.sites.codeMatrix q * (d.sites.rotated m.r.Q q)ᴴ

theorem visible (q : Σ w,I w) (P : d.sites.Profile q) (j : P.J) :
    d.sites.active q * P.L.V j = P.L.V j := by
  have he : d.sites.active q * P.E j = P.E j := by
    rw [← P.panel.total,Matrix.sum_mul,sum_eq_single_of_mem j (mem_univ _)]
    · exact P.panel.sectors.idem _
    exact fun l _ h => P.panel.sectors.orth _ _ h
  have ht : P.E j * P.L.V j = P.L.V j := by
    rw [← P.L.supp,Matrix.mul_assoc,P.L.iso,Matrix.mul_one]
  calc
    _ = d.sites.active q * (P.E j * P.L.V j) := by rw [ht]
    _ = _ := by rw [← Matrix.mul_assoc,he,ht]

theorem columns_eq {U : (Σ w,I w) → Matrix D D ℂ}
    (h : ∀ q,U q * d.sites.rotated m.r.Q q =
      Sites.matrixAtPort pin m.u q * d.sites.codeMatrix q)
    (q : Σ w,I w) (P : d.sites.Profile q) (j : P.J) :
    m.columns q * P.L.V j = U q * P.L.V j := by
  have he : d.sites.rotated m.r.Q q * (d.sites.rotated m.r.Q q)ᴴ = d.sites.active q := by
    rw [Sites.rotated,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (m.r.Q q).val,
      Channel.rot_right,Matrix.one_mul]
    rfl
  rw [columns,← h,Matrix.mul_assoc (U q),he,Matrix.mul_assoc,visible]

variable {S : d.sites.Selection}

abbrev Plans (S : d.sites.Selection) :=
  Spin.PlacementData S pin m.columns (m.r.refined pin)

theorem reports (hv : Large v D b M) (B : m.Plans S)
    (w t : ∀ u, Channel.Filtration.Local.Directions (m.r.localDirections u))
    (hr : S.ReplayedAt (d.sites.observers (m.r.updated w t) (Sites.budget (Fintype.card D) b)
      (Spectra.actual (m.r.updated w t)) (ReplayOp.position D)) (ReplayOp.position D) (m.r.updated w t))
    (a : Input ℂ D I) (ha : ∀ u l,star (a u l) * a u l = 1)
    (hg : ∀ u l,Good v (a u l) ∧ Good v (star (a u l)))
    (he : ∀ u x, Local.act pin m.u (d.sites.pad (m.r.coordinatesAt w t)) u x =
      a u (kind pin (m.r.refined pin) u x) * complexify v m.h u x) :
    Reports pin (m.r.refined pin) v (fun c => (B c).data) (complexify v m.h) := by
  obtain ⟨U,hu,hd,hcols,hx⟩ := m.r.spin_chart pin w t rfl (fun _ => rfl) m.u m.unitary
  have hz := m.scans (f := m.r.updated w t) hv hu a ha
    (fun u x => (congrFun (hx u) x).trans (he u x))
  let B' : Spin.PlacementData S pin U (m.r.refined pin) := fun c =>
    { B c with
      fits := fun j => by
        rw [← m.columns_eq hcols _ (S.item _) j]
        exact (B c).fits j }
  refine ⟨_,Tint.of_units a hg he,?_⟩
  exact Spin.certifies B' hr (fun q => Local.apply_other pin q) (fun _ => rfl)
    hz hu hd hx

end Holant.Many.Restart.ChartEntry
