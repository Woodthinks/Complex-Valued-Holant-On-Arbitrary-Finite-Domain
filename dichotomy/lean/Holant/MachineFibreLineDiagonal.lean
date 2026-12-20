import Holant.MachineFibreLineFrame
import Holant.ClassicalRegisteredFrameUnit
import Holant.ClassicalRouteTransferLift
import Holant.ClassicalRouteSlotReduction

/-! A diagonal change invisible on the complex line is also
invisible in its residue comparison. Both implications are needed
when the visited edge is used as the exit of a later step. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Chart Chart.Transfer Pauli.Route
open scoped Classical

variable {D K L : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]
  {ν : Descent.Place L} {φ : K →+* L} {Q : Relay.Label D ℂ} {R : Relay.Label D K}

omit [Fintype D] in
theorem lineUnit_diag (u : D → ν.Aˣ) :
    Along ν (Matrix.diagonal (fun i => ν.A.subtype (u i).val))
      (Matrix.diagonal (fun i => ν.reduce (u i).val)) := by
  refine ⟨Matrix.diagonal (fun i => (u i).val),?_,?_⟩ <;>
    ext i j <;> by_cases e : i = j <;> simp [e]

theorem lineFrame_units (s : SpinFrame D L) (u : D → ν.Aˣ)
    (fixed : let A := Matrix.diagonal (fun i => ν.A.subtype (u i).val)
             let B := Matrix.diagonal (fun i => ν.A.subtype ((u i)⁻¹).val)
             C A B * s.1.reframe s.1 Q * C B A = s.1.reframe s.1 Q) :
    LineFrame ν φ (s.withDiagonalUnits (fun i => Units.map ν.reduce.toMonoidHom (u i))) Q R ↔
      LineFrame ν φ s Q R := by
  let g := Coordinates.diagonalUnits (fun i => Units.map ν.reduce.toMonoidHom (u i))
  have first := lineUnit_diag u
  have last := lineUnit_diag (ν:=ν) (fun i => (u i)⁻¹)
  have fix (T : Relay.Label D L) (z : Along ν (s.1.reframe s.1 Q) T) :
      g.reframe g T = T := by
    have r := (((first.transfer_conjugation last).mul z).mul (last.transfer_conjugation first))
    erw [fixed] at r
    exact r.functional z
  change Along ν (s.1.reframe s.1 Q)
    ((g.compose s.2).reframe (g.compose s.2) (R.map φ)) ↔ _
  rw [Coordinates.compose_reframe]
  constructor
  · intro h
    have e := g.injective g (fix _ h)
    rw [e] at h
    exact h
  · intro h
    rw [fix _ h]
    exact h

end Holant.Oracle.Transfer
