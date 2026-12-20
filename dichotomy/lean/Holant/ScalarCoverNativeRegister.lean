import Holant.ScalarCoverNativeIndex
import Holant.ScalarCoverNativeLoad
import Holant.ScalarCoverRegisterAddresses
import Holant.ScalarCoverRegisterSum

/-! Transport an occupied sector to the actual register book. A packet
letter at a retained axis is exactly a column of the chosen head packet
in the physical spin coordinates. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  {book : NormalBook n} {edge : Fin G.edges → Equiv.Perm Unit}
  {q : ∀ e,n.scan.Selection.J (headAt (Many.ends G) e)}
  (s : book.NativeSector edge q)

local notation "B" => n.placement.viewed
local notation "reg" => (B).KeptWire edge s.occupation
local notation "spin" => (B).axisCarrier s.occupation

variable {d : Data D} {a : ℕ} (R : Data.PhysicalLayout d a)
  (formal : AxisWire (W:=n.scan.Selection) (pin:=Many.ends G) (Ω:=Unit) ↪ Fin (d.formalSize a))
  (support : ∀ i,i ∈ Set.range (n.placement.viewed.formalRetained edge s.occupation formal) ↔ R.retained i)
  (degree : ∀ w : n.placement.viewed.KeptWire edge s.occupation,
    Fintype.card (n.placement.viewed.axisCarrier s.occupation w.val) = R.degree (formal w.val))

local notation "idx" => (s.registerIndex R formal support)

/-- The local register part, now summed over the physical spin word. -/
def registerTrace : k :=
  (B).registerContraction edge s.occupation s.compatible n.restart.aligned (idx) n.place s.entries.reg
    (s.registerSpin R formal support degree)

def pureTrace : k := (B).pureContraction edge s.occupation s.compatible n.restart.aligned s.blocks s.matrices

def scalarWeight : k := ∏ u,(s.weight u : k)

theorem scalarWeight_ne : s.scalarWeight ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun u _ => (s.weight u).ne_zero

theorem registerTrace_eq :
    (∑ y : (B).KeptWord edge s.occupation, ∏ u : Unit × Fin G.vertices,
      n.place.reduce (s.entries.reg u ((B).keptRow edge s.occupation s.compatible n.restart.aligned y u))) =
        s.registerTrace R formal support degree :=
  (B).registerContraction_eq edge s.occupation s.compatible n.restart.aligned (idx) n.place s.entries.reg
    (s.registerSpin R formal support degree)

variable (count : d.C × Fin a → ℕ)
  (line : ∀ i,Fin (count (R.registeredPlace i)) → Relay.Label (Fin (R.regDegree i)) k)

def registerPacket (w : (reg)) :
    Fin (count (R.registeredPlace ((idx) w))) → Relay.Label ((spin) w.val) k :=
  let read := s.axisSpin R formal support degree w
  fun j => (line ((idx) w) j).submatrix (read.prodCongr read) (read.prodCongr read)

theorem registerPacket_entry (w : (reg)) (j : Fin (count (R.registeredPlace ((idx) w))))
    (u v : (spin) w.val × (spin) w.val) :
    let read := s.axisSpin R formal support degree w
    s.registerPacket R formal support degree count line w j u v =
      line ((idx) w) j (read u.1,read u.2) (read v.1,read v.2) := rfl

abbrev physicalFibre := s.fibre (s.registerPacket R formal support degree count line)

theorem labelledSum_physicalFibre :
    labelledSum (Many.ends G) (n.scan.Selection.J ∘ headAt (Many.ends G)) n.placement.plan.mask q y =
      s.scalarWeight * (s.physicalFibre R formal support degree count line).value :=
  s.exactValue (fun w => Fin (count (R.registeredPlace ((idx) w))))
    (s.registerPacket R formal support degree count line)

theorem physicalFibre_value :
    (s.physicalFibre R formal support degree count line).value =
      s.registerTrace R formal support degree * s.pureTrace :=
  (B).solverFibre_numbered edge s.occupation s.compatible n.restart.aligned s.blocks
    (s.registerPacket R formal support degree count line) s.matrices (idx) n.place s.entries.reg
    (s.registerSpin R formal support degree)

theorem physicalFibre_load (z : (s.physicalFibre R formal support degree count line).Marks)
    (live : (s.physicalFibre R formal support degree count line).valid z) :
    ((s.physicalFibre R formal support degree count line).load z).value ≠ 0 ↔
      s.registerTrace R formal support degree ≠ 0 := by
  kernel_exact (apply_raw%
    ((B).solverFibre_register_support edge s.occupation s.compatible n.restart.aligned s.blocks
      (s.registerPacket R formal support degree count line) s.matrices (idx) n.place
      s.entries.reg (s.registerSpin R formal support degree))
    z live)

include line in
/-- The scalar and diagonal corrections are fixed by the native book.
No cancellation of a zero register or a zero pure sum is used. -/
theorem labelledSum_physical :
    labelledSum (Many.ends G) (n.scan.Selection.J ∘ headAt (Many.ends G)) n.placement.plan.mask q y =
      s.scalarWeight * (s.registerTrace R formal support degree * s.pureTrace) := by
  exact (s.labelledSum_physicalFibre R formal support degree count line).trans
    (congrArg (s.scalarWeight * ·) (s.physicalFibre_value R formal support degree count line))

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
