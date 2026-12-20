import Holant.MachineRegisteredFaceIncidence
import Holant.ClassicalRouteFramedPair

/-! A change of port and the calibrated choice of row frames commute.
The calculation keeps track of entrywise conjugation at the tail. -/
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

namespace Selection

variable {X Y : Type}

def faceMove (b : Bool) (p : Y ≃ X) (A : Channel.Op X) : Channel.Op Y :=
  (faceAction b A).submatrix p p

theorem faceMove_mul [Fintype X] [Fintype Y] (b : Bool) (p : Y ≃ X) (A B : Channel.Op X) :
    faceMove b p (A * B) = faceMove b p A * faceMove b p B := by
  unfold faceMove
  rw [Matrix.submatrix_mul_equiv]
  cases b
  · rfl
  · change ((A * B).map (starRingEnd ℂ)).submatrix p p =
      (A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ)).submatrix p p
    rw [Matrix.map_mul]

theorem faceMove_adj (b : Bool) (p : Y ≃ X) (A : Channel.Op X) :
    faceMove b p Aᴴ = (faceMove b p A)ᴴ := by
  cases b <;> rfl

theorem faceMove_heq [Nonempty Y] (b : Bool) (p : Y ≃ X) (hp : ∀ z,HEq (p z) z)
    (A : Channel.Op X) : HEq (faceMove b p A) (faceAction b A) := by
  have e : X = Y := type_eq_of_heq (hp (Classical.arbitrary Y))
  subst X
  have pe : p = Equiv.refl Y := Equiv.ext fun z => eq_of_heq (hp z)
  subst p
  rfl

variable {x y : W.Point} {b : Bool}

theorem PortFace.slotAction (h : PortFace x y b) (ids : ∀ p,N.e p = Equiv.refl D)
    {K : W.Charts M} (charts : W.Coherent K) (hx : W.witnessed x) (hy : W.witnessed y)
    (p : SpaceAt y ≃ SpaceAt x) (hp : ∀ z,HEq (p z) z) (A : Channel.Op (SpaceAt x)) :
    Selection.slotAction y (faceMove b p A) = faceAction b (Selection.slotAction x A) ∧
      (packetAdmits (packets K) x hx A ↔
        packetAdmits (packets K) y hy (faceMove b p A)) := by
  cases b
  · change y = x at h
    subst y
    have eq : faceMove false p A = A := eq_of_heq (faceMove_heq false p hp A)
    rw [eq]
    exact ⟨rfl,Iff.rfl⟩
  · obtain ⟨R,g⟩ := h
    have back (z : SpaceAt x) : HEq (p.symm z) z :=
      (hp (p.symm z)).symm.trans (p.apply_symm_apply z).heq
    exact g.slotAction_face ids charts hx A _ p.symm back (faceMove_heq true p hp A)

theorem PortFace.frame (h : PortFace x y b) {F : W.Slots} (opposite : W.Opposite F)
    (p : SpaceAt y ≃ SpaceAt x) (hp : ∀ z,HEq (p z) z) :
    (chosen F y).val = faceMove b p (chosen F x).val := by
  cases b
  · change y = x at h
    subst y
    exact (eq_of_heq (faceMove_heq false p hp (chosen F x).val)).symm
  · obtain ⟨R,g⟩ := h
    ext i j
    have col := g.columns opposite (p i) i (hp i) (p j)
    rw [Matrix.mul_apply,Finset.sum_eq_single j] at col
    · rw [g.delta,ite_eq_left (hp j),one_mul,Matrix.conjTranspose_apply] at col
      change _ = star ((chosen F x).val (p i) (p j))
      rw [← col,star_star]
    · intro k _ diff
      rw [g.delta,ite_eq_right (fun e => diff (eq_of_heq (e.symm.trans (hp j)))),zero_mul]
    · simp

theorem PortFace.move_calibrated (h : PortFace x y b) {F : W.Slots} (opposite : W.Opposite F)
    (p : SpaceAt y ≃ SpaceAt x) (hp : ∀ z,HEq (p z) z) (A : Channel.Op (SpaceAt x)) :
    (chosen F y).val * faceMove b p A * (chosen F y).valᴴ =
      faceMove b p ((chosen F x).val * A * (chosen F x).valᴴ) := by
  rw [h.frame opposite p hp,faceMove_mul,faceMove_mul,faceMove_adj]

end Selection
end Holant.Pauli.Sites
