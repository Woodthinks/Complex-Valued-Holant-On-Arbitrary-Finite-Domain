import Holant.ChannelFlagFactorCost
import Holant.ChannelFlagGaussContent
import Holant.ChannelFlagPaletteLift
import Holant.ChannelFlagPriced

/-!
# Integral charts from an empirical fit

The tuple factors provide the rational costs. A change of the menu
representative by integral diagonal unit phases leaves the coordinate
chart itself unchanged. The same place supplies both lifts.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Holant.Many.Restart
open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder
open Channel.Filtration Descent
open Channel.Filtration.Physical (Input edge)

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] {v : Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
    {d : Data v pin X} {p b : ℕ} {M : Finset ℂ}

structure Fitted (d : Data v pin X) (b : ℕ) (M : Finset ℂ) where
  r : d.sites.Toral
  w : ∀ s,Channel.Filtration.Local.Directions (r.localDirections s)
  t : ∀ s,Channel.Filtration.Local.Directions (r.localDirections s)
  c : W → ℂ
  nonzero : ∀ s,c s ≠ 0
  scales : ∏ s,c s = d.form.scale
  arity : ∀ s,Fintype.card (I s) ≤ b
  u : Many.Group C D
  preserves : Physical.Respects (r.refined pin) u
  unitary : ∀ i,Triangular.dot (u i) = 1
  phases : ∀ s,Channel.Filtration.Local.UnitPalette v M (r.labelsAt pin s)
    (Local.act pin u (d.sites.pad (r.coordinatesAt w t)) s)

namespace Fitted
variable (m : Fitted d b M)

abbrev table := Local.act pin m.u (d.sites.pad (m.r.coordinatesAt m.w m.t))
abbrev factors := m.r.chartFactor m.w m.t m.c

theorem live : ∀ s x,m.factors s x ≠ 0 :=
  m.r.chartFactor_ne m.w m.t m.c m.nonzero

theorem represents :
    Physical.Multiple pin (m.r.refined pin) m.factors m.table
      (Local.act pin m.u (d.chartInput m.r m.c)) :=
  m.r.paired_chart m.w m.t m.c d.aligned m.preserves

variable [CharP k p] (hp : p.Prime) (hv : v.Rational p)
    (hm : Channel.Filtration.Local.Admissible v M)

include hp hv in
theorem variation :
    Weight.lift (costs v p (m.r.P pin) m.factors) ∈ Weight.Pattern.variations m.r.values := by
  refine m.r.cost_of_orders pin v hp m.w m.t m.c m.nonzero ?_
  intro s x
  have hx := m.live s ((m.r.P pin).tuple s x)
  exact (v.totalOrd_has hp hx (v.value (hv _ hx).choose_spec)).symm

def entry : ChartEntry d p b M where
  r := m.r
  c := m.c
  nonzero := m.nonzero
  scales := m.scales
  arity := m.arity
  u := m.u
  preserves := m.preserves
  unitary := m.unitary
  a := m.factors
  live := m.live
  orders s x := hv _ (m.live s x)
  cost := m.variation hp hv
  h s x := ⟨m.table s x,((m.phases s).integral hm x).1⟩
  dual s x := ⟨star (m.table s x),((m.phases s).integral hm x).2⟩
  opposite _ := rfl
  represents := m.represents
  phases := m.phases

theorem entry_complex : complexify v (m.entry hp hv hm).h = m.table := rfl

theorem entry_dual : complexify v (m.entry hp hv hm).dual = fun s =>
    Channel.Filtration.Local.adj (m.table s) := rfl

end Fitted
end Holant.Many.Restart
