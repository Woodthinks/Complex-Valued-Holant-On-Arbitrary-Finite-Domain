import Holant.ScalarCoverNativeLine
import Holant.ScalarCoverPacketCertificate

/-! The protected physical projectors give a full packet in the
residue field with the exact local alphabet bound. -/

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
local notation "W" => n.scan.Selection
local notation "a₀" => (s.occupation u.1 u.2)
local notation "keep₀" => (retained s.occupation u)
local notation "slot₀" => (fun i : (keep₀) => (W).Row u.2 (a₀).val i.val)
local notation "charts₀" => (fun p => (n.placement.charts p).F)
local notation "available₀" => ((n.scan.flat book.original).available)
local notation "basis₀" => (siteBasis (charts₀) n.restart.valid (available₀) u.2 (a₀).val)


theorem nativeLine_certificate (i : (keep₀)) (hp : (Fintype.card ((slot₀) i) : k) ≠ 0) :
    PacketCertificate (s.nativeLine u i) := by
  let _ : AddCommGroup (s.nativeTag u i) := ((basis₀) i).group
  let T := ((basis₀) i).T
  let U := rowFrame n.placement.slots u.2 (a₀).val i.val
  have src : ∀ j,Relay.Source n.place.A.subtype n.place.reduce (RingHom.id k)
      (T.changed U.val U.valᴴ j) (s.nativeLine u i j) := s.nativeLine_source u i
  exact ⟨T.cardinality,T.specialized_cut (rot_left U) n.place.A.subtype_injective src,
    T.specialized_search (rot_right U) (rot_left U) n.place.A n.place.reduce
      (Channel.Filtration.Physical.all_units n.place) (RingHom.id k) le_rfl hp src⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
