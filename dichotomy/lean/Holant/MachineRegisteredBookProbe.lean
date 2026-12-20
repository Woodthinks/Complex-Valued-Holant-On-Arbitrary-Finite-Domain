import Holant.MachineRegisteredTensor
import Holant.ScalarBookRetained
import Holant.ClassicalPacketExpectation

/-! Change a packet probe from the local sector coordinates to the
fixed row of the physical book. The row phase cancels even when the
probe vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Change Quadratic Quadratic.Follows
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Cook.Directed.Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {F : W.Slots} {f : Input ℂ D I} {L : Set ℂ} {v : V}
  (b : Book F f L v) (a : Occupied W f v)

def packetChart (F : W.Slots) (v : V) (a : W.LabelsAt v) :=
  W.localChart v a * (CutProfile.productFrame (rowFrame F v a))ᴴ

omit [DecidableEq D] in
theorem packetChart_move (A : Channel.Op (I v → D))
    (T : Channel.Op (Config (W.Row v a.val)))
    (eq : A = expand (W.localChart v a.val) T) :
    let C := packetChart F v a.val
    let U := CutProfile.productFrame (rowFrame F v a.val)
    Cᴴ * A * C = U * T * Uᴴ := by
  have iso : (W.localChart v a.val)ᴴ * W.localChart v a.val = 1 :=
    (Slot.Array.grid (W.grids v)).iso a.val
  dsimp only [packetChart]
  rw [eq,expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (W.localChart v a.val)ᴴ,iso,Matrix.one_mul,
    ← Matrix.mul_assoc (W.localChart v a.val)ᴴ,iso,Matrix.one_mul]

omit [DecidableEq D] in
theorem packetChart_test (A : Channel.Op (I v → D))
    (T : Channel.Op (Config (W.Row v a.val)))
    (eq : A = expand (W.localChart v a.val) T) :
    let C := packetChart F v a.val
    let M := Cᴴ * A * C
    let u := W.ketAt f v a.val
    dualOf (b.g a) ⬝ᵥ (M *ᵥ b.g a) = dualOf u ⬝ᵥ (T *ᵥ u) ∧
      (Follows (b.g a) (dualOf (b.g a)) M ↔ Follows u (dualOf u) T) := by
  let U := CutProfile.productFrame (rowFrame F v a.val)
  let u := W.ketAt f v a.val
  have iso : Uᴴ * U = 1 := kron_iso (fun i => (rowFrame F v a.val i).val)
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (rowFrame F v a.val i).property)
  have form : b.g a = (b.κ a)⁻¹ • (U *ᵥ u) := by
    have h : U *ᵥ u = b.κ a • b.g a := funext (b.form a)
    rw [h,inv_smul_smul₀ (b.phase_ne_zero a)]
  dsimp only
  refine Follows.transport U iso (inv_ne_zero (b.phase_ne_zero a)) form ?_
  rw [packetChart_move (F := F) a A T eq,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    Matrix.mul_assoc,iso,Matrix.mul_one,Matrix.mulVec_mulVec]

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
