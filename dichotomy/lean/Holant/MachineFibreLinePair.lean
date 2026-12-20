import Holant.MachineFibreLineTurn
import Holant.MachineFibreLineReverse

/-! Projective lines on a physical point and the exact transfer law
for a bond, prior to specialization. -/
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


namespace Selection
open Slot.Toral Slot.Hilbert Oracle.Transfer Oracle.Chart Assembly

def PhysicalLines (F : W.Registering) (x : W.Point) (Q : Op (D × D)) : Prop :=
  ∃ P,Lines F x P ∧ Q = W.pointLift x * P * (W.pointLift x)ᴴ

variable (F : W.Registering) {x : W.Point}

theorem physicalLines_iff (hx : W.witnessed x) (Q : Op (D × D)) :
    PhysicalLines F x Q ↔
      ∃ i,Q = W.pointLift x * (packet F x hx).T.lineProjector i * (W.pointLift x)ᴴ := by
  constructor
  · rintro ⟨_,⟨_,i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨hx,i,rfl⟩,rfl⟩

variable [DecidableEq D] {f : ∀ v,Config (Local I (fun _ => D) v) → ℂ}
  (hf : W.Flat f) (v : V) (a : W.LabelsAt v) {c : ℂ}
  (i j : W.Positions v) (hr : Change.Ready (c • W.ketAt f v a)) (b : hr.Bond i j)
  (Q : Change.Paired (c • W.ketAt f v a) i j)

include hf b in
theorem pure_line_transfer (Z : Matrix (W.Row v a j) (W.Row v a i) ℂ) (inv : Q.W * Z = 1)
    (P : Op (W.Row v a i × W.Row v a i)) :
    let X : Matrix (D × D) (W.Row v a i × W.Row v a i) ℂ := W.pointLift (W.point v a i)
    let Y : Matrix (D × D) (W.Row v a j × W.Row v a j) ℂ := W.pointLift (W.point v a j)
    linePush (W.transition f v i j a) (X * P * Xᴴ) =
      lineSide true (Y * Relay.pass Q.W Z P * Yᴴ) := by
  let X : Matrix (D × D) (W.Row v a i × W.Row v a i) ℂ := W.pointLift (W.point v a i)
  let Y : Matrix (D × D) (W.Row v a j × W.Row v a j) ℂ := W.pointLift (W.point v a j)
  let A : Matrix (W.Row v a i × W.Row v a i) (W.Row v a j × W.Row v a j) ℂ := adjointAction Q.W
  have unit : Xᴴ * X = 1 := W.pointLift_iso (W.point v a i)
  dsimp only
  erw [W.transition_pure i j a hf hr b Q,linePush_C,swap_expand,
    pass_action Z inv (hf.proportional a hr b Q)]
  change (X * A * Yᵀ)ᴴ * (X * P * Xᴴ) * (X * A * Yᵀ) =
    Yᵀᴴ * (Aᴴ * P * A) * Yᵀ
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᴴ X,unit,Matrix.one_mul,
    ← Matrix.mul_assoc Xᴴ X,unit,Matrix.one_mul]

variable (H : Physical S) (avail : ∀ u,Available (N.P u) S (f u))

include hf b H avail in
theorem physicalLines_bond (marked : W.witnessed (W.point v a i)) (R : Op (D × D)) :
    PhysicalLines F (W.point v a j) R ↔
      ∃ P,PhysicalLines F (W.point v a i) P ∧
        linePush (W.transition f v i j a) P = lineSide true R := by
  obtain ⟨Q⟩ := b.extract
  obtain ⟨Z,inv,_,labels⟩ := pair_lines F H avail v a hr b Q marked
  constructor
  · rintro ⟨L,hL,rfl⟩
    obtain ⟨P,hP,rfl⟩ := (labels L).mp hL
    exact ⟨_,⟨P,hP,rfl⟩,pure_line_transfer hf v a i j hr b Q Z inv P⟩
  · rintro ⟨_,⟨P,hP,rfl⟩,h⟩
    have h' := h.symm.trans (pure_line_transfer hf v a i j hr b Q Z inv P)
    exact ⟨_,(labels _).mpr ⟨P,hP,rfl⟩,congrArg (lineSide true) h'⟩

include hf b H avail in
theorem physicalLines_step (marked : W.witnessed (W.point v a i)) (P : Op (D × D))
    (src : PhysicalLines F (W.point v a i) P) :
    ∃ R,PhysicalLines F (W.point v a j) R ∧
        linePush (W.transition f v i j a) P = lineSide true R := by
  obtain ⟨Q⟩ := b.extract
  obtain ⟨Z,inv,_,labels⟩ := pair_lines F H avail v a hr b Q marked
  obtain ⟨L,hL,rfl⟩ := src
  exact ⟨_,⟨_,(labels _).mpr ⟨L,hL,rfl⟩,rfl⟩,pure_line_transfer hf v a i j hr b Q Z inv L⟩

end Selection
end Holant.Pauli.Sites
