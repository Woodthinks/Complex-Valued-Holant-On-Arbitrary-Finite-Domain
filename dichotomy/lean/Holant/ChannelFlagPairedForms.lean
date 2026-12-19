import Holant.ChannelFlagRoutePlacement
import Holant.ClassicalRouteFramedReverse

/-! The physical placement gives one finite menu for the pure pairs
outside the registered slots, independent of the orientation in which
the pair is read. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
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

theorem placed_all_route_forms {scale e : ℕ} (hscale : 0 < scale) (he : 0 < e)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e) {M K : FiniteForm.Menu}
    (hK : FiniteForm.Enough K (Fintype.card D))
    (hM : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y], Fintype.card Y ≤ Fintype.card D →
      FiniteForm.ProjectiveCover M Y (periodOrder D scale e)) :
    ∃ (θ : s.PhaseTables) (P : s.Placed K),
      s.Selection.Period (s.r.updated s.adjusted θ) (periodOrder D scale e) ∧
      ∀ (x y : s.Selection.Point) (T : Matrix (SpaceAt x) (SpaceAt y) ℂ),
        ¬s.Selection.witnessed x → ¬s.Selection.witnessed y →
        s.Selection.Travel (s.r.updated s.adjusted θ) x y T → ∃ c : ℂ,c ≠ 0 ∧
          ∀ u v, (c • ((chosen P.slots x).val * T * (chosen P.slots y).valᴴ)) u v ∈ M.values := by
  obtain ⟨θ,P,keep,hθ,hkeep,hPath,hForms⟩ := s.place_route_forms hscale he hbound hK hM
  refine ⟨θ,P,hθ,?_⟩
  intro x y T hx hy g
  by_cases hsel : keep x
  · exact hForms x y T hx hy hsel g
  have hflip := (hkeep y).mpr (mt (hPath x y T hx hy g).mpr hsel)
  obtain ⟨U,hU⟩ := to_peer x
  obtain ⟨V,hV⟩ := to_peer y
  obtain ⟨n,h⟩ := g.counted
  have hR := (h.reverse_coefficients hU hV).travel
  obtain ⟨c,hc,hc'⟩ := hForms _ _ _ (mt hV.witnessed.mpr hy) (mt hU.witnessed.mpr hx) hflip hR
  exact ⟨c,hc,reverse_framed_entries hU hV P.opposite T M.values hc'⟩

theorem placed_pure_pair_forms {scale e : ℕ} (hscale : 0 < scale) (he : 0 < e)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e) {M K : FiniteForm.Menu}
    (hK : FiniteForm.Enough K (Fintype.card D))
    (hM : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y], Fintype.card Y ≤ Fintype.card D →
      FiniteForm.ProjectiveCover M Y (periodOrder D scale e)) :
    ∃ (θ : s.PhaseTables) (P : s.Placed K),
      s.Selection.Period (s.r.updated s.adjusted θ) (periodOrder D scale e) ∧
      ∀ (v : W) (a : s.Selection.LabelsAt v) (c : ℂ)
        (h : Change.Ready (c • s.Selection.ketAt (s.r.updated s.adjusted θ) v a))
        (i j : s.Selection.Positions v) (_hb : h.Bond i j)
        (Q : Change.Paired (c • s.Selection.ketAt (s.r.updated s.adjusted θ) v a) i j),
        let x := s.Selection.point v a i
        let y := s.Selection.point v a j
        let T : Matrix (SpaceAt x) (SpaceAt y) ℂ := Q.W
        ¬s.Selection.witnessed x → ¬s.Selection.witnessed y → ∃ z : ℂ,z ≠ 0 ∧
          ∀ u v, (z • ((chosen P.slots x).val * T * (chosen P.slots y).valᵀ)) u v ∈ M.values := by
  obtain ⟨θ,P,hθ,hForms⟩ := s.placed_all_route_forms hscale he hbound hK hM
  refine ⟨θ,P,hθ,?_⟩
  intro v a c h i j hb Q x y T hx hy
  obtain ⟨U,hU⟩ := to_peer y
  have g := (Leap.pair v a c h i j hb Q hU).travel
  obtain ⟨z,hz,hZ⟩ := hForms x (s.Selection.peer y) (T*U) hx (mt hU.witnessed.mpr hy) g
  exact ⟨z,hz,hU.pair_entries P.opposite T M.values hZ⟩

end Holant.Many.Restart.EmpiricalScan
