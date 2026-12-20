import Holant.ResidueIntrinsicChoice
import Holant.ResidueIntrinsicEquality

/-! Native rows satisfy the exact projected-line criterion in the
physical frame fixed before the residue-field search. -/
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

set_option maxHeartbeats 1250000 in
theorem native_exact {m : ℕ}
    (unitDim : ∀ i,free₀ i → (Fintype.card (row₀ i) : k) ≠ 0)
    (size : ∀ i,free₀ i → Fintype.card (row₀ i) ^ 2 ≤ m) :
    Seed.ExactLines rowKet free₀ physLine m := by
  obtain ⟨h,retained,G,inv,Q,_,actual⟩ := book.native_coefficients v a T
  let C := fun i => Matrix.diagonal (fun z => n.place.A.subtype (h i z).val) * U₀ i
  have avail (i) := book.choose_entry v a T i (C i)
    (fun free => book.untouched v a T h retained free) (unitDim i)
  choose E marked read using avail
  have test := book.tests_at v a T E (fun i => marked i.val i.property)
  rw [← actual]
  exact IntrinsicRow.exact_lines E Q test (G := G) (fun i => (inv i).1) read size

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
