import Holant.ChannelFlagEmpiricalScan
import Holant.ChannelFlagPhasedPassage
import Holant.ChannelFlagCalibratedSlots
import Holant.ChannelFlagBooksSpin
import Holant.ChannelFlagSurveyCover

/-! A passing restart produces a physical placement plan and a cohesive
two-sided survey at every choice of toral phases. The same coordinates
retain the finite calibration on all registered points. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

abbrev Selection := s.terminal.selection

theorem flat (t : ∀ u, Local.Directions (s.r.localDirections u)) :
    s.Selection.Flat (s.r.updated s.adjusted t) :=
  flat_corrected s.diagonal d.valid s.full s.corrects s.complete t

theorem normalized {F : s.Selection.Slots} (hF : s.Selection.Reads s.diagonal F)
    (t : ∀ u, Local.Directions (s.r.localDirections u)) :
    s.Selection.Normalized (s.r.updated s.adjusted t) s.diagonal F :=
  (s.flat t).phased_normalized s.diagonal d.valid s.adjusted t s.dual hF

structure Placed (s : EmpiricalScan d b) (M : FiniteForm.Menu) where
  charts : s.Selection.Charts M
  coherent : s.Selection.Coherent charts
  slots : s.Selection.Slots
  reads : s.Selection.Reads s.diagonal slots
  opposite : s.Selection.Opposite slots
  marked : ∀ (x : s.Selection.Point) (h : s.Selection.witnessed x),
    chosen slots x = (charts x.1).U x.2.1 x.2.2 h
  plan : Plan pin s.diagonal slots
  viewed : plan.Viewed

namespace Placed

variable {s} {M : FiniteForm.Menu} (p : Placed s M)

abbrev table (t : ∀ u, Local.Directions (s.r.localDirections u)) :=
  Many.Local.act pin p.plan.u (d.sites.pad (s.r.coordinatesAt s.adjusted t))

theorem source (t : ∀ u, Local.Directions (s.r.localDirections u)) :
    p.viewed.Source (s.r.updated s.adjusted t) (p.table t) where
  physical := d.valid
  available := (s.flat t).available
  complete := (s.flat t).ready
  normal := s.normalized p.reads t
  agrees := p.viewed.read_all s.adjusted t
  occupied := p.viewed.covered d.aligned (s.r.coordinatesAt s.adjusted t)

theorem retained (x : s.Selection.Point) (h : s.Selection.witnessed x) :
    chosen p.slots x = (p.charts x.1).U x.2.1 x.2.2 h :=
  p.marked x h

end Placed

theorem placed_with_frames {M : FiniteForm.Menu} (K : s.Selection.Charts M)
    (hK : s.Selection.Coherent K) (F : s.Selection.Slots) (hF : s.Selection.Reads s.diagonal F)
    (ho : s.Selection.Opposite F)
    (hm : ∀ (x : s.Selection.Point) (h : s.Selection.witnessed x),
      chosen F x = (K x.1).U x.2.1 x.2.2 h) :
    Nonempty (Placed s M) := by
  obtain ⟨P⟩ := Pauli.Sites.Selection.plan F pin d.aligned d.valid hF
  obtain ⟨B,_⟩ := P.view rfl (fun _ => rfl) s.dual ho s.adjusted 0
  exact ⟨⟨K,hK,F,hF,ho,hm,P,B⟩⟩

theorem placed {M : FiniteForm.Menu} (hM : FiniteForm.Enough M (Fintype.card D)) :
    Nonempty (Placed s M) := by
  obtain ⟨K,hK⟩ := s.calibrate hM
  have hF := calibratedSlots_reads s.diagonal K d.valid
  have ho := calibratedSlots_opposite s.diagonal K s.dual hK
  exact s.placed_with_frames K hK (calibratedSlots s.diagonal K) hF ho
    (calibratedSlots_marked s.diagonal K)

theorem uniform_placement (D : Type) [Fintype D] :
    ∃ M : FiniteForm.Menu, FiniteForm.Enough M (Fintype.card D) :=
  FiniteForm.enough _

end Holant.Many.Restart.EmpiricalScan
