import Holant.MachineRegisteredFaceBasis
import Holant.ChannelFlagRegisteredOpposite
import Holant.ChannelFlagWalkWire

/-! A coherent choice of packet bases transports an operator along
either orientation of a wire. The proposition that the operator lies
on a measured line does not remember its label. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli.Sites
open Matrix Channel Many.Local
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Cook.Directed.Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {M : FiniteForm.Menu}

namespace Profile

variable {t : N.Sources} {P : N.Profile t.val} {Q : N.Profile (N.σ t.val)}

theorem probe_flip (e : Q = P.reverse (t := t)) (ids : N.e t.val = Equiv.refl D)
    {K : P.Charts M} {L : Q.Charts M} (charts : HEq L (K.reverse (t := t)))
    (x : P.Point) (h : P.Marked x.1 x.2)
    (A : Channel.Op (P.Fiber x)) (B : Channel.Op (Q.Fiber (flip t e x))) (he : HEq B (faceAction true A)) :
    let y := flip t e x
    Slot.action (Q.L.position y.2 y.1) B = faceAction true (Slot.action (P.L.position x.2 x.1) A) ∧
    ((K.F x.1 x.2 h).T.OnLine A ↔
      (L.F y.1 y.2 ((flip_mark t e x).mpr h)).T.OnLine B) := by
  subst Q
  obtain rfl := eq_of_heq charts
  obtain rfl := eq_of_heq he
  exact ⟨(Slot.action_facing (P.L.position x.2 x.1) A _ ids).symm,
    (K.F x.1 x.2 h).T.onLine_facing_iff A⟩

end Profile

namespace Selection

variable {x y : W.Point} {R : Matrix (SpaceAt x) (SpaceAt y) ℂ}

def slotAction (x : W.Point) (A : Channel.Op (SpaceAt x)) :=
  Slot.action ((W.item x.1).L.position x.2.2 x.2.1) A

def packetAdmits (F : W.Registering) (x : W.Point) (h : W.witnessed x) (A : Channel.Op (SpaceAt x)) : Prop :=
  (F x.1 x.2.1 x.2.2 h).T.OnLine A

private theorem face_back {X Y : Type} [Nonempty X] (p : X ≃ Y) (hp : ∀ z,HEq (p z) z)
    (A : Channel.Op X) (B : Channel.Op Y) (he : HEq B (faceAction true A)) : HEq A (faceAction true B) := by
  have h : Y = X := type_eq_of_heq (hp (Classical.arbitrary X))
  subst Y
  obtain rfl := eq_of_heq he
  exact (show A = faceAction true (faceAction true A) by
    ext i j
    exact (star_star (A i j)).symm).heq

theorem Wire.slotAction_face (wire : W.Wire x y R) (ids : ∀ p,N.e p = Equiv.refl D)
    {K : W.Charts M} (charts : W.Coherent K)
    (h : W.witnessed x) (A : Channel.Op (SpaceAt x)) (B : Channel.Op (SpaceAt y))
    (p : SpaceAt x ≃ SpaceAt y) (hp : ∀ z,HEq (p z) z)
    (same : HEq B (faceAction true A)) :
    slotAction y B = faceAction true (slotAction x A) ∧
      (packetAdmits (packets K) x h A ↔
        packetAdmits (packets K) y (wire.witnessed.mp h) B) := by
  cases wire with
  | forward t a => exact Profile.probe_flip (W.dual t) (ids _) (charts t) a h A B same
  | backward t a =>
    have hf := Profile.probe_flip (W.dual t) (ids _) (charts t) a
      ((Profile.flip_mark t (W.dual t) a).mp h) B A (face_back p hp A B same)
    refine ⟨?_,hf.2.symm⟩
    unfold slotAction
    rw [hf.1]
    ext i j
    exact (star_star _).symm

end Selection
end Holant.Pauli.Sites
