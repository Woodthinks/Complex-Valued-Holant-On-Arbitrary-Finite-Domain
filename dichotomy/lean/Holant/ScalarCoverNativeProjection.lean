import Holant.ScalarCoverNativeData
import Holant.ScalarCoverIntegralNormalize
import Holant.ScalarCoverIntegralReduced

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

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
namespace NativeSector
open Channel.Filtration.Physical Channel.Filtration.ReplayOp
variable {book edge} {q : ∀ e, (n.scan.Selection).J (headAt (Many.ends G) e)} (s : book.NativeSector edge q)
  {Γ : (n.placement.viewed).KeptWire edge s.occupation → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : (n.placement.viewed).KeptWire edge s.occupation, Γ e → Relay.Label ((n.placement.viewed).axisCarrier s.occupation e.val) k)

/-- The stored pure normalization already implies the determinant identity
at the chosen place. -/
theorem determinant : ReducedRows s.occupation s.blocks n.place book.table s.entries :=
  PureNormalization.reduced_det s.occupation s.blocks n.place book.table
    (a:=s.entries) s.normalized

abbrev fibre := (B).reducedSolverFibre edge s.occupation s.compatible n.restart.aligned
  s.blocks n.place book.table Q s.entries s.matrices

theorem support :
    labelledSum (Many.ends G) ((W).J ∘ headAt (Many.ends G)) n.placement.plan.mask q y ≠ 0 ↔
      (s.fibre Q).value ≠ 0 := by
  rw [s.exactValue Γ Q,mul_ne_zero_iff]
  exact ⟨And.right,fun live => ⟨Finset.prod_ne_zero_iff.mpr (fun u _ => (s.weight u).ne_zero),live⟩⟩

end NativeSector

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
