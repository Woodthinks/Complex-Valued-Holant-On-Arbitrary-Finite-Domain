import Holant.ChannelFlagEmpiricalChart
import Holant.ChannelFlagWalkBudget
import Holant.ChannelFlagSaturatedMenu

/-! The stationary scan supplies the same coordinate grid to the
integral reports and the signed-cover budget. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Pauli Cook.Directed Channel.Filtration
open Channel.Filtration.Physical (Input Surveys)
open Channel.Filtration.ReplayOp
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M) {L : Finset ℂ} (t : ∀ u, Local.Directions (s.r.localDirections u))

def fitted (c : W → ℂ) (hc : ∀ w, c w ≠ 0) (hprod : ∏ w, c w = d.form.scale)
    (hphase : ∀ w, Local.UnitPalette v L (s.r.labelsAt pin w) (P.table t w)) :
    Fitted d b L where
  r := s.r
  w := s.adjusted
  t := t
  c := c
  nonzero := hc
  scales := hprod
  arity := s.arity
  u := P.plan.u
  preserves := P.plan.preserves
  unitary := P.plan.unitary
  phases := hphase

variable {p n : ℕ} [CharP k p] (hp : p.Prime) (hv : v.Rational p)
  (hL : Local.Admissible v L)

/-- A placement with a bounded projective period and a coefficient
palette supplies the integral descent menu in its actual coordinates. -/
theorem integral_menu (c : W → ℂ) (hc : ∀ w, c w ≠ 0) (hprod : ∏ w, c w = d.form.scale)
    (hphase : ∀ w, Local.UnitPalette v L (s.r.labelsAt pin w) (P.table t w))
    (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n) (hn : 0 < n)
    (hbound : max (Fintype.card D) (Compressed.bound (Fintype.card D) hn) < p)
    (hlarge : Large v D b L)
    (havoid : v.Avoids (Mass.scan (Sites.budget (Fintype.card D) b) (spectra D b)))
    {normal : Input k D I → Prop}
    (hout : normal ((P.fitted t c hc hprod hphase).entry hp hv hL).answer) :
    Nonempty (Menu p normal d) := by
  let m := P.fitted t c hc hprod hphase
  let core := P.source t
  let grid : m.Plans s.Selection := P.plan.grids core.physical
  let Q : Surveys pin (fun i => (grid i).data) m.table m.opposite := core.surveys
  let o := s.observed m rfl rfl
  have hb := core.budget d.aligned P.opposite (s.phased_recurrent t) hperiod hn
  obtain ⟨g⟩ := Fitted.Observed.lifts (m := m) hp hv hL grid Q core.surveys_cohesive hlarge
  exact ⟨Fitted.Observed.menu hp hv hL o havoid hlarge grid Q g hb hbound hout⟩

end Holant.Many.Restart.EmpiricalScan.Placed
