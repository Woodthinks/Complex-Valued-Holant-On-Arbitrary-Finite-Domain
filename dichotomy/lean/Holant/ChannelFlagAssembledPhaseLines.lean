import Holant.ChannelFlagCutInterference
import Holant.ClassicalRoutePhaseAggregate
import Holant.ClassicalRoutePhaseHistory

/-! Raising the assembled phase on any unregistered slot to the common
root order keeps only the contribution associated with its selected
cut layer, if it has one. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Slot.Toral
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {t : s.PhaseTables} {scale e : ℕ}
  {J : Type} [Fintype J] {a : J → s.unregistered t}
  (F : ∀ j, RootedCut s t scale e (a j)) (keep : J → Prop) (θ : s.PhaseTables)
  (hθ : ∀ u i, s.r.angles (θ u) i = ∑ c, if keep c then (F c).atPort ⟨u,i⟩ else 0)

private def contribution (x : s.unregistered t) (j : J) : SpaceAt x.val → ℝ :=
  axis ((s.diagonal x.val.1).label x.val.2.1) x.val.2.2 (if keep j then (F j).atPort x.val.1 else 0)

include hθ in
private theorem assembled_phase (x : s.unregistered t) :
    pointPhase s.diagonal θ x.val = angleGate (coordinates s.diagonal x.val) (∑ j, contribution F keep x j) := by
  rw [pointPhase,hθ,map_sum]
  rfl

omit [Fintype J] in
private theorem contribution_small (x : s.unregistered t) (j : J)
    (h : keep j → Unregistered.trace (s.flat t) (s.phased_supports t) x ≠
      Unregistered.trace (s.flat t) (s.phased_supports t) (a j)) :
    ∃ c : ℂ,c ≠ 0 ∧ angleGate (coordinates s.diagonal x.val) (contribution F keep x j) ^
      RootedCut.rootOrder (D := D) (scale := scale) (e := e) = c • 1 := by
  by_cases hx : keep j
  · obtain ⟨c,hc,h⟩ := (F j).other_layer x (h hx)
    exact ⟨c,hc,by simpa only [contribution,ite_eq_left hx] using h⟩
  exact ⟨1,one_ne_zero,by simp only [contribution,ite_eq_right hx,map_zero,angleGate_zero,one_pow,one_smul]⟩

include hθ in
theorem assembled_scalar (x : s.unregistered t)
    (h : ∀ j, keep j → Unregistered.trace (s.flat t) (s.phased_supports t) x ≠
      Unregistered.trace (s.flat t) (s.phased_supports t) (a j)) :
    ∃ c : ℂ,c ≠ 0 ∧ (pointPhase s.diagonal θ x.val) ^
      RootedCut.rootOrder (D := D) (scale := scale) (e := e) = c • 1 := by
  rw [assembled_phase F keep θ hθ]
  exact angleGate_sum_scalar _ _ Finset.univ (contribution F keep x)
    (fun j _ => contribution_small F keep x j (h j))

include hθ in
theorem assembled_line (x : s.unregistered t) (j : J) (hj : keep j)
    (h : ∀ i, i ≠ j → keep i → Unregistered.trace (s.flat t) (s.phased_supports t) x ≠
      Unregistered.trace (s.flat t) (s.phased_supports t) (a i)) :
    let l := RootedCut.rootOrder (D := D) (scale := scale) (e := e)
    ∃ c : ℂ,c ≠ 0 ∧ (pointPhase s.diagonal θ x.val)^l = c •
      ((s.diagonal x.val.1).phaseAt x.val.2.1 x.val.2.2 ((F j).atPort x.val.1))^l := by
  rw [assembled_phase F keep θ hθ]
  obtain ⟨c,hc,e⟩ := angleGate_sum_line _ _ Finset.univ (contribution F keep x) j (Finset.mem_univ _)
    (fun i _ hi => contribution_small F keep x i (h i hi))
  exact ⟨c,hc,by simpa only [contribution,ite_eq_left hj] using e⟩

end Holant.Many.Restart.EmpiricalScan
