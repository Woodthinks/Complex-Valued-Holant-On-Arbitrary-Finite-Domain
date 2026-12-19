import Holant.ChannelFlagEmpiricalChart
import Holant.MachineWeylLocated

/-! Recover the line register in the actual placed row frame. This is
the register of its calibrated packet, moved by exactly the frame used
in the book, rather than by an independent auxiliary basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed

open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Oracle.Chart.Weyl
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu} (P : s.Placed M)
  (x : s.Selection.Point) (hx : s.Selection.witnessed x)

abbrev packet := (P.charts x.1).F x.2.1 x.2.2 hx

abbrev rowRegister (i : Fin (P.packet x hx).n) :=
  (P.packet x hx).T.changed (chosen P.slots x).val (chosen P.slots x).valᴴ i

theorem rowRegister_entry (i : Fin (P.packet x hx).n) (u v : SpaceAt x × SpaceAt x) :
    P.rowRegister x hx i u v ∈ (Projective.projectorMenu M (Fintype.card D)).values := by
  have hf : (P.packet x hx).T.Located M (chosen P.slots x) ((P.charts x.1).c x.2.1 x.2.2 hx) := by
    rw [P.marked x hx]
    exact (P.charts x.1).found _ _ _
  exact (P.packet x hx).T.located_projector hf ((s.Selection.item x.1).L.slot_le x.2.1 x.2.2) i u v

theorem rowRegister_applicable : Applicable (Fintype.card D) (P.rowRegister x hx) :=
  (P.packet x hx).T.located_applicable (chosen P.slots x) ((s.Selection.item x.1).L.slot_le x.2.1 x.2.2)

end Holant.Many.Restart.EmpiricalScan.Placed
