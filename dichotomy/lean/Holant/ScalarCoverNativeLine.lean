import Holant.ScalarCoverRetainedResidue
import Holant.ScalarCoverNativeData
import Holant.ChannelFlagRegisteredCoverFit
import Holant.ResidueTerminalBookNorm

/-! The physical book already protects the local norm and every
registered projector entry. Descending these projectors and the book
row gives a test of the actual retained factor. -/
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

abbrev nativeTag (i : (keep₀)) := Fin ((basis₀) i).n

theorem nativeTag_nonempty (i : (keep₀)) : Nonempty (s.nativeTag u i) := by
  let _ : AddCommGroup (s.nativeTag u i) := ((basis₀) i).group
  exact ⟨0⟩

abbrev originalLine (i : (keep₀)) (j : s.nativeTag u i) :=
  retainedProjector (F:=n.placement.slots) (a₀) (charts₀) n.restart.valid (available₀) i j

theorem originalLine_integral (i : (keep₀)) (j : s.nativeTag u i)
    (p t : (slot₀) i × (slot₀) i) : s.originalLine u i j p t ∈ n.place.A := by
  let loc := (W).point u.2 (a₀).val i.val
  have witness : (W).witnessed loc := ((W).keep_iff u.2 (a₀).val i.val).mp
    ((W).contains _ n.restart.valid (available₀) u.2 (a₀).val i.property)
  have listed : s.originalLine u i j p t ∈ (Projective.projectorMenu M (Fintype.card D)).values :=
    n.placement.rowRegister_entry loc witness j p t
  by_cases zero : s.originalLine u i j p t = 0
  · simp [zero]
  · have good := n.conditions.extraUnits _ (.inr (.inr (.inr (.inl listed)))) zero
    exact (n.place.A.valuation_le_one_iff _).mp good.le

def nativeLineLift (i : (keep₀)) (j : s.nativeTag u i) : Relay.Label ((slot₀) i) n.place.A :=
  Matrix.of fun p t => ⟨s.originalLine u i j p t,s.originalLine_integral u i j p t⟩

def nativeLine (i : (keep₀)) (j : s.nativeTag u i) : Relay.Label ((slot₀) i) k :=
  (s.nativeLineLift u i j).map n.place.reduce

theorem nativeLine_source (i : (keep₀)) (j : s.nativeTag u i) :
    Relay.Source n.place.A.subtype n.place.reduce (RingHom.id k)
      (s.originalLine u i j) (s.nativeLine u i j) := ⟨s.nativeLineLift u i j,rfl,rfl⟩

theorem nativeLine_along (i : (keep₀)) (j : s.nativeTag u i) :
    Along n.place (s.originalLine u i j) (s.nativeLine u i j) := ⟨s.nativeLineLift u i j,rfl,rfl⟩

theorem book_pairing_live :
    n.place.reduce (∑ z,book.starBookLift u.2 (a₀) z * book.bookLift u.2 (a₀) z) ≠ 0 := by
  let unit := n.place.unitLift (book.rowNorm_good u.2 (a₀))
  have eq : (∑ z,book.starBookLift u.2 (a₀) z * book.bookLift u.2 (a₀) z) = unit.val := by
    apply n.place.A.subtype_injective
    simp only [unit,Place.unitLift_apply,map_sum,map_mul,book.starBookLift_complex,
      book.bookLift_complex,rowNorm]
  rw [eq]
  exact (Units.map n.place.reduce.toMonoidHom unit).ne_zero


end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
