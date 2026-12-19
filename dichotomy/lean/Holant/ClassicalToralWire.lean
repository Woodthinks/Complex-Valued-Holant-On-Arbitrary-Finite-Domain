import Holant.ClassicalToralChange
import Holant.MachineRelayStep

/-!
# Weight transfer along the two orientations of a wire

In the chosen dual frames each physical wire acts as the identity,
and its two traceless spaces coincide.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli
namespace Sites.Profile

open Matrix Channel Gauge Cook.Directed Slot Change
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v} {W : N.Profile p} {t : N.Sources}

abbrev Diagonal.space (A : W.Diagonal r) (x : W.Point) :=
  Slot.Toral.image (A.label x.1) x.2 (toral (N.returnSet p) (r.Q p))

abbrev Diagonal.columns (A : W.Diagonal r) (x : W.Point) := A.F x.1 x.2

variable {B : N.Profile t.val} (A : B.Diagonal r) (x : B.Point)

theorem reverse_space :
    (A.reverse (t := t)).space x = A.space x := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z ∘ N.orientedEquiv t,?_,rfl⟩
    apply (r.frames.transfer t _).mp
    have he : (z ∘ N.orientedEquiv t) ∘ (N.orientedEquiv t).symm = z := by
      funext i
      simp
    exact he.symm ▸ hz
  rintro ⟨z,hz,rfl⟩
  refine ⟨z ∘ (N.orientedEquiv t).symm,(r.frames.transfer t _).mpr hz,?_⟩
  change Slot.Toral.axis (A.label x.1) x.2
    ((z ∘ (N.orientedEquiv t).symm) ∘ N.orientedEquiv t) = _
  simp [Function.comp_def]

theorem diagonal_wire {B' : N.Profile (N.σ t.val)} (e : B' = B.reverse (t := t))
    {A' : B'.Diagonal r} (ha : HEq A' (A.reverse (t := t))) :
    Slot.Toral.Preserves (A.space x) (A'.space (flip t e x))
      ((A.columns x).valᴴ * wire t e x * (A'.columns (flip t e x)).valᴴᵀ) := by
  subst B'
  have h := eq_of_heq ha
  subst A'
  change Slot.Toral.Preserves (A.space x) ((A.reverse (t := t)).space x)
    ((A.columns x).valᴴ * (1 : Op (B.Fiber x)) * ((A.columns x).valᴴᵀ)ᴴᵀ)
  rw [reverse_space,Matrix.mul_one, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.transpose_transpose, Matrix.conjTranspose_conjTranspose, rot_left]
  exact Slot.Toral.Preserves.refl _

end Sites.Profile

end Holant.Pauli

