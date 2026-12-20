import Holant.ScalarCoverNativeSectors
import Holant.ScalarCoverNativeMask
import Holant.ScalarCoverNativeLoad
import Holant.ScalarCoverIntegralFibreLive

/-! The integral book and the terminal solver use the same registered
coefficients. A scalar per site and diagonal units on pure legs account
for the change to the actual input. The resulting numerical contraction
is exactly the labelled sector sum in the output field. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Tour PhaseFlow.Palette Holant.Pauli.Torus
open scoped Classical

private theorem preservesFromDiagonal {P k : Type} [Field k] {A B : P → Type}
    (ν : Descent.Place k) (N : ∀ p,Matrix (A p) (B p) ν.A)
    (M : ∀ p,Matrix (A p) (B p) k) (d : ∀ p,sectorDiagonalAt ν (M p) (N p)) :
    PreservesPureSupport ν N M :=
  sectorDiagonal.preserves (ν:=ν) (M:=M) (N:=N) d

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}

variable {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "B" => n.placement.viewed

variable (edge : Fin G.edges → Equiv.Perm Unit)
namespace NativeSector
open Channel.Filtration.Physical Channel.Filtration.ReplayOp
variable {book edge} {q : ∀ e, (n.scan.Selection).J (headAt (Many.ends G) e)} (s : book.NativeSector edge q)
  {Γ : (n.placement.viewed).KeptWire edge s.occupation → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : (n.placement.viewed).KeptWire edge s.occupation, Γ e → Relay.Label ((n.placement.viewed).axisCarrier s.occupation e.val) k)

shared_theorem active :=
  apply_raw% ((B).reducedSolverFibre_active edge s.occupation s.compatible n.restart.aligned s.blocks
    n.place book.table Q) s.entries s.matrices
    (apply_raw% (preservesFromDiagonal n.place s.entries.val.pure) s.matrices s.diagonal)

end NativeSector

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
