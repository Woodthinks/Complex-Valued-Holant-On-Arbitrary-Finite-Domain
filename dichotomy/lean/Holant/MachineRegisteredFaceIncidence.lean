import Holant.MachineRegisteredFaceWire
import Holant.ChannelFlagPortReads

/-! A selected port has the same block and axis as the wire head.
The numerical and physical assignments use this incidence even when
the two ends of the wire lie at the same vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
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

theorem sector_flip {t : N.Sources} {P : N.Profile t.val} {Q : N.Profile (N.σ t.val)}
    (eq : Q = P.reverse (t := t)) (ids : N.e t.val = Equiv.refl D) (b : Bool) :
    HEq (fun j => faceAction (!b) (Q.E j)) (fun j => faceAction b (P.E j)) := by
  subst Q
  apply heq_of_eq
  funext j
  change faceAction (!b) (Conditional.mirror (N.e t.val) (P.E j)) = _
  rw [ids]
  cases b
  · exact P.panel.sectors.adj j
  · exact congrArg Matrix.transpose (P.panel.sectors.adj j).symm

end Profile

namespace Selection

open Pauli.Torus

variable {pin : (Σ v,I v) ≃ C × Bool}
  (aligned : Aligned N.sides pin) (ids : ∀ p,N.e p = Equiv.refl D)

private theorem faces_undo {D : Type} (b : Bool) (M : Channel.Op D) :
    faceAction b (faceAction b M) = M := by
  cases b
  · rfl
  · ext i j
    exact star_star _

omit [Fintype D] [Nonempty D] in
private theorem congr_sector {A B : Type} {P : A → Channel.Op D} {Q : B → Channel.Op D}
    (h : HEq P Q) {x : A} {y : B} (e : HEq x y) : P x = Q y := by
  have eq := type_eq_of_heq e
  subst B
  rw [eq_of_heq h,eq_of_heq e]

include aligned ids in
theorem head_sector_face (p : Σ v,I v) (a : (W.item p).J)
    (j : (W.item (headAt pin (pin p).1)).J) (same : HEq j a) :
    faceAction (pin p).2 ((W.item (headAt pin (pin p).1)).E j) = (W.item p).E a := by
  let U (q : Σ v,I v) := fun m => faceAction (pin q).2 ((W.item q).E m)
  have eq : HEq (U (headAt pin (pin p).1)) (U p) := by
    refine Eq.mpr (aligned.at_port (fun q => HEq (U q) (U p)) ?_ p) HEq.rfl
    intro t
    have pair : HEq (U (N.σ t.val)) (U t.val) := by
      unfold U
      rw [show pin (N.σ t.val) = ((pin t.val).1,!(pin t.val).2) from aligned t]
      exact Profile.sector_flip (W.dual t) (ids _) _
    exact propext ⟨fun h => pair.symm.trans h,fun h => pair.trans h⟩
  have read := congr_sector eq same
  unfold U at read
  rw [show pin (headAt pin (pin p).1) = ((pin p).1,false) from pin.apply_symm_apply _] at read
  change (W.item (headAt pin (pin p).1)).E j = faceAction (pin p).2 ((W.item p).E a) at read
  rw [read,faces_undo]

def PortFace (x y : W.Point) (b : Bool) : Prop :=
  if b then ∃ R,W.Wire x y R else y = x

variable {x y : W.Point} {b : Bool}

private theorem point_ext (base : x.1 = y.1) (a : HEq x.2.1 y.2.1) (i : HEq x.2.2 y.2.2) :
    x = y := by
  obtain ⟨p,j,k⟩ := x
  obtain ⟨q,t,u⟩ := y
  change p = q at base
  subst q
  exact Sigma.ext rfl (Eq.heq (Prod.ext (eq_of_heq a) (eq_of_heq i)))

include aligned in
theorem portFace_head (x y : W.Point) (base : x.1 = headAt pin (pin y.1).1)
    (a : HEq x.2.1 y.2.1) (i : HEq x.2.2 y.2.2) : PortFace x y (pin y.1).2 := by
  unfold PortFace
  split
  next side =>
    obtain ⟨R,wire⟩ := W.to_peer y
    have location : x.1 = (W.peer y).1 := by
      rw [base]
      apply pin.injective
      rw [headAt,pin.apply_symm_apply,wire.ends aligned,side]
      rfl
    have eq : x = W.peer y :=
      point_ext location (a.trans wire.coordinates.1) (i.trans wire.coordinates.2)
    rw [eq]
    exact ⟨Rᵀ,wire.reverse⟩
  next side =>
    have pos : x.1 = y.1 := by
      rw [base]
      exact congrArg pin.symm (show ((pin y.1).1,false) = pin y.1 from
        Prod.ext rfl (Bool.eq_false_iff.mpr side).symm) |>.trans (pin.symm_apply_apply _)
    exact (point_ext pos a i).symm

theorem PortFace.hit (h : PortFace x y b) (f : ∀ v,(I v → D) → ℂ) :
    W.hit f x ↔ W.hit f y := by
  cases b
  · change y = x at h
    rw [h]
  · obtain ⟨_,wire⟩ := h
    exact wire.hit f

end Selection
end Holant.Pauli.Sites
