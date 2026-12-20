import Holant.ScalarCoverNativeCriterion
import Holant.ScalarCoverNativeLine
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Chart.Transfer
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  {book : NormalBook n} {edge : Fin G.edges → Equiv.Perm Unit}
  {q : ∀ e,n.scan.Selection.J (headAt (Many.ends G) e)}
  (s : book.NativeSector edge q)

open Channel.Filtration.ReplayOp Oracle.Chart.Weyl
open Pauli.Sites.Selection.Plan.Viewed.Book

variable (u : Unit × Fin G.vertices)
local notation "a₀" => (s.occupation u.1 u.2)
local notation "charts₀" => (fun p => (n.placement.charts p).F)
local notation "available₀" => ((n.scan.flat book.original).available)

set_option maxHeartbeats 155000 in
theorem register_tested :
    Tested (s.nativeLine u) (n.place.reduce ∘ s.entries.reg u) :=
  lifted_row_test s.occupation s.blocks n.place book.table s.entries u
    (charts₀) n.restart.valid (available₀)
    (book.bookLift u.2 (a₀)) (book.starBookLift u.2 (a₀))
    (book.bookLift_complex u.2 (a₀)) (book.starBookLift_complex u.2 (a₀))
    (s.book_pairing_live u) (s.nativeLine u) (s.nativeLine_source u)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
