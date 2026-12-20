import Holant.MachineRegisteredBookPacketPoint
import Holant.MachineRegisteredBookNative

/-! Free letters are starts of the propagation closure. Their packets
can be recovered in the physical row frame without a global assignment. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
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
variable (i : (n.scan.Selection).Positions v) (hi : T.ready.Free i)
local notation "loc₀" => ((W).point v a.val i)

include T hi in
theorem free_witness : (W).witnessed loc₀ := by
  have starts : (W).starts f loc₀ := ⟨v,a.val,T.c,T.ready,i,hi,rfl⟩
  have hit : (W).hit f loc₀ := Oracle.Propagation.includes _ _ _ _ starts
  have mem := ((W).retained_iff f v a.val i).mpr hit
  exact ((W).keep_iff v a.val i).mp
    ((W).contains _ n.restart.valid (n.scan.flat book.original).available v a.val mem)

local notation "A₀" => (n.placement.packet loc₀ (book.free_witness v a T i hi))

set_option maxHeartbeats 830000 in
theorem book_packet (hp : (Fintype.card (row₀ i) : k) ≠ 0) :
    letI : AddCommGroup (Fin (A₀).n) := (A₀).group
    ∃ E : Projective.ReducedPacket (A₀).T n.place (U₀ i),
      ∀ P' : Relay.Label (row₀ i) k,
        (∃ j,Seed.projector ((E.U j).map n.place.reduce) ((E.V j).map n.place.reduce) = P') ↔
          ∃ P : Relay.Label (row₀ i) ℂ,Pauli.Sites.Selection.Lines charts₀ loc₀ P ∧
            Along n.place (between (U₀ i) (U₀ i)ᴴ * P * between (U₀ i)ᴴ (U₀ i)) P' :=
  point_packet (n := n) loc₀ (book.free_witness v a T i hi) hp

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
