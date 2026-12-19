import Holant.ClassicalFinitePauli
import Holant.MachineFuseMirror

/-!
# Opposite orientations of a registered system

A conjugated frame on the opposite side produces the transposed
normalized matrices. The same scalar phases and the same finite menu
serve both orientations.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G]

def opposite (V : Rot X) : Rot X := by
  have u : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  refine ⟨(V.valᴴ)ᵀ,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.conjTranspose_conjTranspose,← Matrix.transpose_mul,u,Matrix.transpose_one]

theorem mirror {T : Projective X G} {V : Rot X} {c : G → ℂ} {M : Menu}
    (h : T.Located M V c) : T.transposed.Located M (opposite V) c := by
  intro i
  obtain ⟨u,v,d,m⟩ := h i
  refine ⟨u,v,?_,fun x y => ?_⟩
  · rw [Projective.transposed_U,← Matrix.transpose_smul,Matrix.det_transpose,d]
  · change ((V.valᴴ)ᵀ * (c i • T.transposed.U i) * ((V.valᴴ)ᵀ)ᴴ) x y ∈ M.values
    rw [Projective.transposed_U,← Matrix.transpose_smul,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      Matrix.conjTranspose_conjTranspose,← Matrix.transpose_mul,← Matrix.transpose_mul,
      ← Matrix.mul_assoc,Matrix.transpose_apply]
    exact m _ _

end FiniteForm

end Holant.Pauli

