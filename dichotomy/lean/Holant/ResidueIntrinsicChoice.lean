import Holant.ResidueIntrinsicTest
import Holant.ResidueIntrinsicPicked
import Holant.MachineRegisteredBookPacket

/-! At a free position use the line packet selected by the common
chart. At the remaining positions a one element alphabet suffices. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)

local notation "row₀" => ((W).Row v a.val)
local notation "U₀" => (fun i => (rowFrame n.placement.slots v a.val i).val)
local notation "ket₀" => (T.c • (W).ketAt f v a.val)

open Oracle.Chart Oracle.Chart.Transfer

local notation "charts₀" => (fun p => (n.placement.charts p).F)
open Quadratic Quadratic.Follows Pauli.Change.IntrinsicRow
local notation "basis₀" => siteBasis charts₀ n.restart.valid (n.scan.flat book.original).available v a.val
local notation "retained₀" => (W).retainedAt f v a.val

local notation "loc₀" => ((W).point v a.val)
local notation "rowKet" => (fun z => Descent.reduce n.place n.actualPrimal v ((B).word v a.val z))
local notation "free₀" => T.ready.Free
local notation "physLine" => (fun (i : (W).Positions v) (R' : Relay.Label (row₀ i) k) =>
  ∃ P : Relay.Label (row₀ i) ℂ,Pauli.Sites.Selection.Lines charts₀ (loc₀ i) P ∧
    Along n.place (between (U₀ i) (U₀ i)ᴴ * P * between (U₀ i)ᴴ (U₀ i)) R')

set_option maxHeartbeats 850000 in
theorem choose_entry (i : (W).Positions v) (C : Channel.Op (row₀ i))
    (eq : free₀ i → C = U₀ i)
    (unitDim : free₀ i → (Fintype.card (row₀ i) : k) ≠ 0) :
    ∃ E : Entry n.place C (free₀ i),
      (∀ hi : i ∈ retained₀,free₀ i → ∀ A,E.Mark A → (basis₀ ⟨i,hi⟩).T.OnLine A) ∧
      (free₀ i → ∀ P' : Relay.Label (row₀ i) k,
        (∃ j,Seed.projector ((E.U j).map n.place.reduce) ((E.V j).map n.place.reduce) = P') ↔
          physLine i P') := by
  by_cases free : free₀ i
  · let T₀ := n.placement.packet (loc₀ i) (book.free_witness v a T i free)
    let _ : AddCommGroup (Fin T₀.n) := T₀.group
    have read := book.book_packet v a T i free (unitDim free)
    obtain ⟨E,mark,proj⟩ := Entry.taken (ν := n.place) (line := physLine i) T₀.T free (eq free) read
    exact ⟨E,fun _ _ => mark,fun _ => proj⟩
  exact ⟨Entry.unused n.place C free,fun _ w => (free w).elim,fun w => (free w).elim⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
