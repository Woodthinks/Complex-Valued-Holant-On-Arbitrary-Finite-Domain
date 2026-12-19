import Holant.ChannelFlagEmpiricalChart
import Holant.ClassicalRouteActualPath

/-! Each unregistered point of the corrected empirical scan has an
actual closed pure history and a physically displayed cut on that
history, with the periodic bounded-power conclusion for the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Pauli Cook.Directed Channel Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

theorem phased_supports (t : ∀ u, Local.Directions (s.r.localDirections u)) :
    ∀ p, SupportOf (marginal I (fun _ => D) (s.r.updated s.adjusted t) p) (d.sites.active p) := by
  rintro ⟨u,i⟩
  rw [marginal,Sites.Toral.updated,s.r.rotatedInput_rho (s.adjusted u) (t u) d.valid]
  exact s.r.expanded_support (s.adjusted u) i

theorem local_periodicCut (t : ∀ u, Local.Directions (s.r.localDirections u))
    (x : s.Selection.Point) (hx : ¬s.Selection.hit (s.r.updated s.adjusted t) x)
    {m : ℕ} (hm : 0 < m) :
    ∃ R : s.Selection.Schedule (fun _ => rfl) (formalAt x) (formalAt x),
      Nonempty (Route.Periodic d.pool (s.Selection.edgePlacement (formalAt x))
        (s.Selection.edgeSectors (formalAt x)) (R.rows d.valid (s.flat t)).relation m) :=
  active_periodicCut d.valid (fun _ => rfl) (s.flat t) (s.phased_supports t)
    (s.phased_recurrent t) x hx hm

end Holant.Many.Restart.EmpiricalScan
