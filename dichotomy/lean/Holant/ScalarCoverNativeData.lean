import Holant.ScalarCoverRowProduct
import Holant.ScalarCoverIntegralReduced
import Holant.ScalarCoverIntegralChosenRow
import Holant.ScalarBookedData
import Holant.ScalarSectorRead
import Holant.ScalarCoverSlots
import Holant.ResidueTerminalMaskBook
import Holant.ResidueToralLift

/-! The native sector data for a booked labelling. Register tests only
require the local factors, so they can be checked independently of
the global contraction identity. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 50000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) (hal : Aligned N.sides pin)
  {f : Input ℂ D I} {k : Type} [Field k] (ν : Descent.Place k)
  {L : Set ℂ} (table : ∀ v, Book F f L v) (edge : C → Equiv.Perm Unit)
  (y : Input k D I)

section Laws
variable {occupation : Unit → ∀ v, Occupied W f v}
  {blocks : ∀ u,CoverBlock (A:=A) (F:=F) occupation u}
  (entries : IntegralRows ν table occupation blocks)
  (matrices : ∀ p : CoverPair occupation blocks, ResiduePair (K:=k) occupation blocks p)
  (weight : Unit × V → kˣ)

def sectorDiagonalAt {ι κ : Type} (m : Matrix ι κ k) (r : Matrix ι κ ν.A) : Prop :=
  ∃ (left : ι → kˣ) (right : κ → kˣ),
    ∀ i j, m i j = (right j : k) * ν.reduce (r i j) * (left i : k)

def sectorDiagonal : Prop :=
  ∀ p : CoverPair occupation blocks, sectorDiagonalAt ν (matrices p) (entries.val.pure p)

def sectorLocalValue : Prop :=
  ∀ (u : Unit × V) (z : Config (W.Row u.2 (occupation u.1 u.2).val)),
    y u.2 (B.word u.2 (occupation u.1 u.2).val z) = (weight u : k) *
      (ν.reduce (entries.val.reg u (fun i => z i.val)) * pureLocalProduct occupation blocks matrices u z)

def sectorExactValue (q : ∀ e,W.J (headAt pin e))
    (compatible : ∀ u e, (B.branchNetwork f).label e true
      (occupation (edge e u) ((B.branchNetwork f).site e true)) =
        (B.branchNetwork f).label e false (occupation u ((B.branchNetwork f).site e false))) : Prop :=
  ∀ (Γ : B.KeptWire edge occupation → Type) [∀ e, Fintype (Γ e)]
      (Q : ∀ e : B.KeptWire edge occupation, Γ e → Relay.Label (B.axisCarrier occupation e.val) k),
    labelledSum pin (W.J ∘ headAt pin) P.mask q y =
      (∏ u, (weight u : k)) * (B.reducedSolverFibre edge occupation compatible hal
        blocks ν table Q entries matrices).value

end Laws

set_option genSizeOf false in
set_option genInjectivity false in
/-- A sector presentation fixes all numerical coefficients before any
register packet labels are chosen. -/
structure SectorData (q : ∀ e, W.J (headAt pin e)) where
  occupation : Unit → ∀ v, Occupied W f v
  compatible : ∀ u e, (B.branchNetwork f).label e true
    (occupation (edge e u) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (occupation u ((B.branchNetwork f).site e false))
  labels : (fun e => B.coverSector occupation ((),e)) = q
  blocks : ∀ u, CoverBlock (A:=A) (F:=F) occupation u
  entries : IntegralRows ν table occupation blocks
  normalized : PureNormalization occupation blocks ν table entries
  matrices : ∀ p : CoverPair occupation blocks, ResiduePair (K:=k) occupation blocks p
  diagonal : sectorDiagonal ν table entries matrices
  weight : Unit × V → kˣ
  localValue : sectorLocalValue B ν table y entries matrices weight
  exactValue : sectorExactValue B hal ν table edge y entries matrices weight q compatible

end Holant.Pauli.Sites.Selection.Plan.Viewed

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Tour PhaseFlow.Palette Holant.Pauli.Torus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}

variable {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

variable (edge : Fin G.edges → Equiv.Perm Unit)

abbrev NativeSector (q : ∀ e,(W).J (headAt (Many.ends G) e)) :=
  SectorData (B) n.restart.aligned n.place book.table edge y q

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
