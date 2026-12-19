import Holant.SixData
import Holant.ClassicalScanRun
import Holant.ClassicalTurnRecurrent
import Holant.ClassicalFiniteCharts
import Holant.ChannelFlagSaturatedMenu

/-! A passing recursive restart produces a finite, replayable stationary
scan on a fitted torus. Its terminal profiles have coherent finite charts
and remain complete after the fourth-root correction and toral phase
changes. The scan bounds and the spectral exclusions only use the
alphabet size and the arity bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Many.Restart

open Pauli Cook.Directed Channel.Filtration
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ}

namespace Data

def scanLayout (d : Data v pin X) (hb : ∀ u, Fintype.card (I u) ≤ b) :
    Sites.Scan.Layout d.sites b (Fintype.card D) where
  port u := (Fintype.equivFin (I u)).toEmbedding.trans (Fin.castLEEmb (hb u))
  size _ := le_rfl
  priority q := if q.2.isNone then 0 else 1
  earlier _ _ _ := by simp

end Data

open Pauli.Sites.Selection (filteredAt corrected)

structure EmpiricalScan (d : Data v pin X) (b : ℕ) where
  arity : ∀ u, Fintype.card (I u) ≤ b
  r : d.sites.Toral
  w : ∀ u, Local.Directions (r.localDirections u)
  z : ∀ u, Local.Directions (r.localDirections u)
  fitted : ∀ u, r.fitted (w u)
  corrects : ∀ u, r.Corrects (w u) (z u)
  spectral : ∀ u i x, (Real.exp ((z u i).val (r.a ⟨u,i⟩ x)) : ℂ) ∈ spectra D b
  prepared : d.sites.Prepared (filteredAt r w) (Sites.budget (Fintype.card D) b)
    (spectra D b)
  initial : d.sites.Scan
  terminal : d.sites.Scan
  steps : ℕ
  atomic : ∀ p, Fintype.card (initial.slot p).U.J = 1 ∧
    Fintype.card (initial.slot p).U.L.I = 1
  chain : Sites.Scan.Chain d.valid
    (Sites.Observes.gather d.sites (filteredAt r w) (Sites.budget (Fintype.card D) b)
      (spectra D b) (ReplayOp.position D))
    (d.scanLayout arity) initial terminal steps
  bound : steps ≤ Fintype.card (Σ u, I u) * Sites.scanLimit (Fintype.card D)
  scanned : terminal.selection.Scanned
    (d.sites.observers (filteredAt r w) (Sites.budget (Fintype.card D) b) (spectra D b)
      (ReplayOp.position D)) (ReplayOp.position D)
  full : terminal.selection.FullAt (filteredAt r w)
  complete : terminal.selection.CompleteAt (filteredAt r w)
  diagonal : terminal.selection.Diagonal r
  dual : terminal.selection.Dual r diagonal

namespace Data

theorem empiricalScan (d : Data v pin X) (hb : ∀ u, Fintype.card (I u) ≤ b) :
    Nonempty (EmpiricalScan d b) := by
  obtain ⟨r⟩ := d.sites.toral_exists d.valid
  obtain ⟨w,hw,hf⟩ := d.empirical r hb
  choose z hz hs using fun u =>
    r.correction (w u) d.valid (d.directions r) (hw u) (hb u)
  obtain ⟨U,Y,l,ha,hc,hl,hr,_,hu,he⟩ := Sites.Scan.run d.valid hf
    (Sites.Observes.gather d.sites (filteredAt r w) _ _ (ReplayOp.position D))
    (d.scanLayout hb)
  obtain ⟨A,hA⟩ := Y.selection.diagonalize r d.valid
  exact ⟨⟨hb,r,w,z,hw,hz,hs,hf,U,Y,l,ha,hc,hl,hr,hu,he,A,hA⟩⟩

end Data

namespace EmpiricalScan

variable (s : EmpiricalScan d b)

abbrev adjusted : ∀ u, Local.Directions (s.r.localDirections u) :=
  fun u => s.r.adjust (s.w u) (s.z u)

theorem corrected_complete : s.terminal.selection.CompleteAt (corrected s.r s.w s.z) :=
  Pauli.Sites.Selection.FullAt.corrected_ready d.valid s.full s.corrects s.complete

theorem phased_complete (t : ∀ u, Local.Directions (s.r.localDirections u)) :
    s.terminal.selection.CompleteAt (s.r.updated s.adjusted t) :=
  s.complete.on_tori s.diagonal s.w s.adjusted t d.valid

theorem phased_recurrent (t : ∀ u, Local.Directions (s.r.localDirections u)) :
    s.terminal.selection.Recurrent (s.r.updated s.adjusted t) :=
  s.terminal.selection.recurrent_on s.diagonal s.w s.adjusted t d.valid s.complete

theorem calibrate {M : FiniteForm.Menu} (hM : FiniteForm.Enough M (Fintype.card D)) :
    ∃ K : s.terminal.selection.Charts M, s.terminal.selection.Coherent K :=
  s.terminal.selection.calibrate hM (fun _ => le_rfl)

def observed {M : Finset ℂ} (m : Fitted d b M) (hr : m.r = s.r)
    (hw : m.w = hr.symm ▸ s.adjusted) :
    m.Observed s.terminal.selection (Sites.budget (Fintype.card D) b) (spectra D b) := by
  cases m with
  | mk r w t c nonzero scales arity u preserves unitary phases =>
    dsimp only at hr hw
    subst r
    exact ⟨s.w,s.z,hw,s.spectral,s.scanned⟩

end EmpiricalScan

theorem scan_exclusions_finite (D : Type) [Fintype D] (b : ℕ) :
    (Mass.scan (Sites.budget (Fintype.card D) b) (spectra D b)).Finite :=
  Mass.scan_finite (spectra_finite b) _

end Holant.Many.Restart
