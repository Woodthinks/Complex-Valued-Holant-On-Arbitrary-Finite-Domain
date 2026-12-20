import Holant.ResidueTerminalBookBond
import Holant.ScalarCoverBookData

/-! Choose the actual physical profile of every occupied terminal book
row using that same book's nonzero coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original

def physicalBlock (v : Fin G.vertices) (a : Occupied W f v) :
    Block (A := n.scan.diagonal) (F := n.placement.slots) («f» := f) v a.val := by
  let z := ((book.table v).nonzero_row a).choose
  have hz := ((book.table v).nonzero_row a).choose_spec
  have live : ket n.placement.slots f v a.val z ≠ 0 :=
    ((book.table v).form a z).trans_ne (mul_ne_zero ((book.table v).phase_ne_zero a) hz)
  exact Classical.choice (block (A := n.scan.diagonal) (F := n.placement.slots)
    n.restart.valid (n.scan.flat book.original).available (n.scan.phased_complete book.original)
    (n.scan.normalized n.placement.reads book.original) v a.val z live)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
