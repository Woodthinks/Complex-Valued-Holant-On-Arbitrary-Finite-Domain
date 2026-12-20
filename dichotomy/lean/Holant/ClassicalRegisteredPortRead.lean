import Holant.MachineRegisteredFaceIncidence
import Holant.ClassicalRouteObservations
import Holant.PassagePorts

/-! A wire-head test controls its incidence at either end, including
the two different incidences of a self-loop. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Many.Local Torus Cook.Directed
open scoped Classical

variable {C D V A Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  {pin : (Σ v,I v) ≃ C × Bool} [Fintype Y]
  {P : Placement C D A} {E : Y → Channel.Op A}

theorem port_sector_read (aligned : Aligned N.sides pin) (ids : ∀ p,N.e p = Equiv.refl D)
    (p : Σ v,I v) (a : Y → W.J (headAt pin (pin p).1)) (b : Y → W.J p)
    (read : Display.Reads S P E (N.position (headAt pin (pin p).1))
      (W.item (headAt pin (pin p).1)).E a)
    (eq : ∀ y,faceAction (pin p).2 ((W.item (headAt pin (pin p).1)).E (a y)) =
      (W.item p).E (b y)) : Display.Reads S P E (N.position p) (W.item p).E b := by
  let q := headAt pin (pin p).1
  let A₀ := fun y => (W.item q).E (a y)
  have origin : pin q = ((pin p).1,false) := pin.apply_symm_apply _
  have same : (fun y => (W.item p).E (b y)) = (fun y => faceAction (pin p).2 (A₀ y)) :=
    (funext eq).symm
  change (P.pair (N.position p)).Allows S
    (Register.control E (fun y => (W.item p).E (b y)))
  rw [same]
  cases side : (pin p).2 with
  | false =>
    have close : q = p := pin.injective (origin.trans (Prod.ext rfl side.symm))
    rw [← close]
    exact read
  | true =>
    have close : N.σ q = p := by
      apply pin.injective
      rw [Toral.other_pin (N := N) (pin := pin) aligned q,origin]
      exact Prod.ext rfl side.symm
    have obs := read.mirror (N.dual q)
    change (P.pair (N.position (N.σ q))).Allows S
      (Register.control E (fun y => Conditional.mirror (N.e q) (A₀ y))) at obs
    have turn : (fun y => Conditional.mirror (N.e q) (A₀ y)) =
        (fun y => faceAction true (A₀ y)) := by
      rw [ids q]
      funext y
      exact congrArg Matrix.transpose ((W.item q).panel.sectors.adj (a y)).symm
    rw [close,turn] at obs
    exact obs

end Holant.Pauli.Sites.Selection
