import Holant.MachineFibreLinePair
import Holant.MachineRelayPairedWire

/-! A wire reflects a physical line on both matrix indices. Packet
enumerations are immaterial on this step. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Sites

open Matrix Holant.Channel Holant.Cook.Directed Conditional Slot Change
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}



open Slot.Hilbert Slot.Toral Oracle.Chart Oracle.Transfer

namespace Profile

variable {t : N.Sources} {A : N.Profile t.val} {B : N.Profile (N.σ t.val)}

def physicalFamily {p : Σ v,I v} {Q : N.Profile p} (F : Q.Packets) (a : Q.Point)
    (L : Op (D × D)) : Prop :=
  let X := lift (Q.L.position a.2 a.1)
  ∃ P,family F a P ∧ L = X * P * Xᴴ

theorem physicalFamily_flip (h : B = A.reverse (t:=t)) (he : N.e t.val = Equiv.refl D)
    (a : A.Point) (F : A.Packets) (K : B.Packets) (agree : HEq K (A.reflect (t:=t) F))
    (L : Op (D × D)) :
    physicalFamily K (flip t h a) (lineSide true L) ↔ physicalFamily F a L := by
  subst B
  let X := lift (A.L.position a.2 a.1)
  let Y := lift (Sites.reverse (N.e t.val) (A.L.position a.2 a.1))
  have eq : Y = Xᴴᵀ := by
    unfold Y
    rw [lift_reverse,he]
    rfl
  have swap (P : Op (A.Fiber a × A.Fiber a)) :
      Y * lineSide true P * Yᴴ = lineSide true (X * P * Xᴴ) := by
    rw [eq,Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      Matrix.conjTranspose_conjTranspose,swap_expand,Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  have lines := (wire_lines (t:=t) rfl a F K agree).2.2.1
  change ∀ P,family K (flip t rfl a) P ↔ ∃ M,family F a M ∧
    P = Relay.pass (1 : Op (A.Fiber a)) (1 : Op (A.Fiber a))ᵀ M at lines
  simp only [Matrix.transpose_one,Relay.pass_identity] at lines
  constructor
  · rintro ⟨P,hP,e⟩
    obtain ⟨M,hM,rfl⟩ := (lines P).mp hP
    exact ⟨M,hM,congrArg (lineSide true) (e.trans (swap M))⟩
  · rintro ⟨P,hP,rfl⟩
    exact ⟨_,(lines _).mpr ⟨P,hP,rfl⟩,(swap P).symm⟩

end Profile

namespace Selection

theorem Wire.physicalLines_flip {F : W.Registering} (agree : W.Agrees F)
    (he : ∀ p,N.e p = Equiv.refl D) {x y : W.Point}
    {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} (wire : W.Wire x y M) (L : Op (D × D)) :
    PhysicalLines F y (lineSide true L) ↔ PhysicalLines F x L := by
  cases wire with
  | forward t a => exact Profile.physicalFamily_flip (W.dual t) (he t.val) a _ _ (agree t) L
  | backward t a =>
    exact (Profile.physicalFamily_flip (W.dual t) (he t.val) a _ _ (agree t) (lineSide true L)).symm

end Selection
end Holant.Pauli.Sites
