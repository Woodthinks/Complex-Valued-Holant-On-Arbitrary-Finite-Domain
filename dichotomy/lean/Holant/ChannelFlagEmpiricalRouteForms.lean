import Holant.ChannelFlagUniformPeriod
import Holant.ClassicalRouteUniformForms

/-! An empirical scan has a phase choice, a graph-independent exponent,
and one finite algebraic menu for its unregistered pure transfers. The
transition forms use a common family of mark-adapted local frames. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Slot.Toral
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

theorem phase_route_forms {scale e : ℕ} (hscale : 0 < scale) (he : 0 < e)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e) {M : FiniteForm.Menu}
    (hM : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y], Fintype.card Y ≤ Fintype.card D →
      FiniteForm.ProjectiveCover M Y (periodOrder D scale e)) :
    ∃ θ : s.PhaseTables,
      s.Selection.Period (s.r.updated s.adjusted θ) (periodOrder D scale e) ∧
      ∃ F : ∀ x : s.unregistered θ, Rot (SpaceAt x.val),
        (∀ x, FiniteForm.Preserves (tag s.diagonal x.val) (F x).val) ∧
        ∀ (x y : s.unregistered θ) (T : Matrix (SpaceAt x.val) (SpaceAt y.val) ℂ),
          s.Selection.Travel (s.r.updated s.adjusted θ) x.val y.val T → ∃ c : ℂ,c ≠ 0 ∧
            ∀ u v, (c • ((F x).val * routeFrame s.diagonal T * (F y).valᴴ)) u v ∈ M.values := by
  obtain ⟨θ,hθ⟩ := s.uniform_period hscale he hbound
  exact ⟨θ,hθ,uniform_route_forms d.valid s.adjusted θ s.dual (s.flat θ) (s.phased_recurrent θ)
    (periodOrder_pos (D := D) scale e) hθ hM⟩

end Holant.Many.Restart.EmpiricalScan
