import Holant.ScalarCoverSectorLabels
import Holant.ScalarCoverRegisterAddresses

/-! Register ordinals and carrier coordinates determined by a live
sector. No unlabelled value computation enters these coordinate choices. -/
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

include support in
theorem register_count : Fintype.card (reg) = R.regBook.entries.length :=
  (B).orderedRetained_count edge s.occupation R formal support

def registerIndex : (reg) ≃ Fin R.regBook.entries.length :=
  ((B).orderedRetainedNumber edge s.occupation formal).trans
    (finCongr (s.register_count R formal support))

local notation "idx" => (s.registerIndex R formal support)

theorem registerIndex_place (w : (reg)) :
    R.registeredPlace ((idx) w) = Data.PhysicalLayout.formalPlaceEquiv d a (formal w.val) :=
  (B).orderedRetained_place edge s.occupation R formal support (s.register_count R formal support) w

include support in
theorem registerIndex_placeCast (w : (reg)) :
    R.registeredPlaceCast (s.register_count R formal support)
      ((B).orderedRetainedNumber edge s.occupation formal w) =
      Data.PhysicalLayout.formalPlaceEquiv d a (formal w.val) :=
  s.registerIndex_place R formal support w

include degree in
theorem registerIndex_degree (w : (reg)) :
    Fintype.card ((spin) w.val) = R.regDegree ((idx) w) :=
  (degree w).trans (R.regDegree_ordered ((B).formalRetained edge s.occupation formal) support
    (s.register_count R formal support) w).symm

def registerSpin (i : Fin R.regBook.entries.length) :
    (B).numberedRetainedCarrier edge s.occupation (idx) i ≃ Fin (R.regDegree i) :=
  Fintype.equivFinOfCardEq ((s.registerIndex_degree R formal support degree ((idx).symm i)).trans
    (congrArg R.regDegree ((idx).apply_symm_apply i)))

def axisSpin (w : (reg)) : (spin) w.val ≃ Fin (R.regDegree ((idx) w)) :=
  (Equiv.cast (congrArg (fun v : (reg) => (spin) v.val) ((idx).symm_apply_apply w).symm)).trans
    (s.registerSpin R formal support degree ((idx) w))


end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
