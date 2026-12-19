import Holant.ClassicalToralAt
import Holant.ClassicalToralMatch
import Holant.ChannelFlagOrientation

/-!
# Mark matching in arbitrary adapted coordinates

The dual spatial frame and every internal unitary change within a
weight class preserve the matching read along a pure passage.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Local Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} (A : W.Diagonal r) {v : V} (a : W.LabelsAt v)

abbrev chosen (F : W.Slots) (x : W.Point) := F x.1 x.2.1 x.2.2

variable [DecidableEq D] (w : ∀ v, Directions (r.localDirections v)) {F : W.Slots}

omit [DecidableEq D] in
theorem preserves_difference (h : Reads A F) (x : W.Point) :
    Slot.Toral.Preserves (weightSpace A x) (weightSpace A x)
      ((coordinates A x).valᴴ * (chosen F x).valᴴ) := by
  have e (u v : SpaceAt x) (hu : ((coordinates A x).valᴴ * (chosen F x).valᴴ) u v ≠ 0) :=
    (tag_iff A x u v).mp (h x.1 x.2.1 x.2.2 u v hu)
  constructor
  · exact fun p hp => ⟨p,hp,fun u v hw => e u v hw p hp⟩
  exact fun p hp => ⟨p,hp,fun u v hw => (e v u hw p hp).symm⟩

variable {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

theorem Passage.matches (H : Physical S) (ha : W.Dual r A) (hf : Reads A F)
    (h : W.Passage (filteredAt r w) x y M) :
    Slot.Toral.Matches (tag A x) (tag A y) ((chosen F x).val * M * (chosen F y).valᵀ) := by
  have t := ((preserves_difference A hf x).adjoint.mul (h.weights A w H ha)).mul
    (preserves_difference A hf y).adjoint.transpose
  rw [inFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.transpose_mul] at t
  simp only [← Matrix.mul_assoc] at t
  rw [Matrix.mul_assoc _ (coordinates A x).val, rot_right, Matrix.mul_one,
    Matrix.mul_assoc _ (coordinates A y).valᴴᵀ, ← Matrix.transpose_mul, rot_right,
    Matrix.transpose_one, Matrix.mul_one] at t
  exact t.matches (tag_iff A x) (tag_iff A y)

end Sites.Selection

end Holant.Pauli

