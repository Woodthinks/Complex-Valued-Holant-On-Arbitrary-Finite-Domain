import Holant.ScalarCoverNativePreservation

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

namespace NativeSector
open Channel.Filtration.Physical Channel.Filtration.ReplayOp
variable {book} {edge : Fin G.edges → Equiv.Perm Unit} {q : ∀ e, (n.scan.Selection).J (headAt (Many.ends G) e)} (s : book.NativeSector edge q)
  {Γ : (n.placement.viewed).KeptWire edge s.occupation → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : (n.placement.viewed).KeptWire edge s.occupation, Γ e → Relay.Label ((n.placement.viewed).axisCarrier s.occupation e.val) k)

/-- In the physical mask frame, the actual local table uses the same
registered entries and weighted pure matrices as the global solver. -/
theorem mask_factorization (v : Fin G.vertices) :
    ∃ c : kˣ, ∀ z : Config ((W).Row v (s.occupation () v).val),
      compressActive (Many.ends G)
        (maskInclusion (K:=k) (fun e => n.placement.plan.mask e (q e)))
        (maskRestriction (K:=k) (fun e => n.placement.plan.mask e (q e)))
        (Descent.reduce n.place n.actualPrimal) v (s.maskDigits v z) = (c : k) *
          (n.place.reduce (s.entries.reg ((),v) (fun i => z i.val)) *
            pureLocalProduct s.occupation s.blocks s.matrices ((),v) z) := by
  obtain ⟨a,output⟩ := n.output_native_units
  let c := (a v)⁻¹ * s.weight ((),v)
  have unit : (a v : k) * (c : k) = (s.weight ((),v) : k) :=
    congrArg Units.val (show a v * c = s.weight ((),v) by simp [c])
  refine ⟨c,?_⟩
  intro z
  rw [compressActive_mask]
  apply mul_left_cancel₀ (a v).ne_zero
  rw [← mul_assoc,unit]
  exact (output v ((B).word v (s.occupation () v).val z)).symm.trans (s.localValue ((),v) z)

end NativeSector

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
