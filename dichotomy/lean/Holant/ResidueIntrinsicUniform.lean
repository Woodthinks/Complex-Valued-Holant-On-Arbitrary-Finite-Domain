import Holant.ResidueIntrinsicActual

/-! The same bound works at every vertex, including one-dimensional slots. -/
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

variable (v : Fin G.vertices) (a : (n.scan.Selection).LabelsAt v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a)

local notation "row₀" => ((W).Row v a)
local notation "U₀" => (fun i => (rowFrame n.placement.slots v a i).val)
local notation "ket₀" => (T.c • (W).ketAt f v a)

open Oracle.Chart Oracle.Chart.Transfer

local notation "charts₀" => (fun p => (n.placement.charts p).F)
open Quadratic Quadratic.Follows Pauli.Change.IntrinsicRow
local notation "basis₀" => siteBasis charts₀ n.restart.valid (n.scan.flat book.original).available v a
local notation "retained₀" => (W).retainedAt f v a

local notation "loc₀" => ((W).point v a)
local notation "rowKet" => (fun z => Descent.reduce n.place n.actualPrimal v ((B).word v a z))
local notation "free₀" => T.ready.Free
local notation "physLine" => (fun (i : (W).Positions v) (R' : Relay.Label (row₀ i) k) =>
  ∃ P : Relay.Label (row₀ i) ℂ,Pauli.Sites.Selection.Lines charts₀ (loc₀ i) P ∧
    Along n.place (between (U₀ i) (U₀ i)ᴴ * P * between (U₀ i)ᴴ (U₀ i)) R')

set_option maxHeartbeats 1050000 in
theorem row_exact {p : ℕ} [CharP k p] (small : Fintype.card D < p) :
    Seed.ExactLines rowKet free₀ physLine (Fintype.card D ^ 2) := by
  have nz : (W).ketAt f v a ≠ 0 := by
    intro zero
    have blank : T.c • (W).ketAt f v a = 0 := (congrArg (fun x => T.c • x) zero).trans (smul_zero _)
    exact T.nz (congrFun blank T.z)
  have bound (i : (W).Positions v) : Fintype.card (row₀ i) ≤ Fintype.card D :=
    ((W).item ⟨v,i.1⟩).L.slot_le (a i.1) i.2
  refine book.native_exact v ⟨a,nz⟩ T (fun i _ h => ?_) (fun i _ => Nat.pow_le_pow_left (bound i) 2)
  exact ((bound i).trans_lt small).not_ge
    (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff k p _).mp h))

theorem all_at {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
    (x : n.scan.Selection.Point) (P : Relay.Label (SpaceAt x) ℂ)
    (h : Pauli.Sites.Selection.Lines (fun p => (n.placement.charts p).F) x P) :
    let F₀ := (chosen n.placement.slots x).val
    ∃ R',Along n.place (between F₀ F₀ᴴ * P * between F₀ᴴ F₀) R' := by
  obtain ⟨hx,j,rfl⟩ := h
  exact packet_along (n := n) x hx j

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
