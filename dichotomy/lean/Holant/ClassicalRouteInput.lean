import Holant.ClassicalRouteProduct
import Holant.ClassicalCross

/-!
# Uniformity on a fixed input sector

The adjoint followed by vectorization and an output trace produces
all input Gram matrices on one common label register. Two of their
ranges containing the same nonzero vector must coincide. Hence a
choice with a full input matrix algebra cannot coexist with only
the scalar line at another choice of local tuples.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A X Y I : Type} [Fintype I] [Fintype A] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq X] [DecidableEq Y] {E : I → Op A}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {R : Placement C D X} {T : Placement C D Y}
  {M : I → Map X Y}

theorem gram_control (H : Physical S) (h : Code S P E) (hg : Available S P E R T M) :
    (P.pair (R.dual.pair R)).Allows S
      (Register.control E (fun i => (M i)ᴴ * M i)) := by
  let L := fun i (p : (X × X) × (Y × Y)) => (M i)ᴴ p.1 p.2
  have hv := vectorize H h (control_adjoint H h.sectors hg)
  rw [Physical.dual_pair] at hv
  have ho := ((swap R.dual R).parallel (swap T.dual T)).seq
    (interleave R R.dual T T.dual)
  have hc : (P.pair ((R.dual.pair R).pair (T.dual.pair T))).Allows S
      (Register.control E (fun i => vecMulVec (L i) (star (L i)))) := by
    have he := ((same P).parallel ho).move hv
    rw [control_move] at he
    exact he
  have hh := ((assoc P (R.dual.pair R) (T.dual.pair T)).move hc).left
  rw [control_left] at hh
  refine Eq.mp (congrArg ((P.pair (R.dual.pair R)).Allows S)
    (congrArg (Register.control E) ?_)) hh
  funext i
  ext x y
  simp only [Channel.left,Matrix.of_apply,Matrix.mul_apply,L,Matrix.vecMulVec_apply,
    Pi.star_apply,Matrix.conjTranspose_apply,star_star]

def input (M : Map X Y) := LinearMap.range Mᴴ.mulVecLin

omit [DecidableEq X] [DecidableEq Y] in
theorem gram_range (N : Map X Y) :
    LinearMap.range (Nᴴ * N).mulVecLin = input N := by
  simpa only [input,Matrix.conjTranspose_conjTranspose] using gram_image Nᴴ

omit [DecidableEq Y] in
theorem fixes_input (N : Map X Y) {v : X × X → ℂ} (hv : v ∈ input N) :
    powerAt (Matrix.posSemidef_conjTranspose_mul_self N) 0 *ᵥ v = v := by
  have ht : v ∈ LinearMap.range
      (powerAt (Matrix.posSemidef_conjTranspose_mul_self N) 0).mulVecLin := by
    rw [Change.power_range,gram_range]
    exact hv
  obtain ⟨u,rfl⟩ := ht
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,powerAt_mul,zero_add]

theorem common_input [DecidableEq I] (H : Physical S) (h : Code S P E)
    (hg : Available S P E R T M) (i j : I)
    {v : X × X → ℂ} (hn : v ≠ 0) (hi : v ∈ input (M i)) (hj : v ∈ input (M j)) :
    input (M i) = input (M j) := by
  have hp := fun i => Matrix.posSemidef_conjTranspose_mul_self (M i)
  have ht := powered H h.sectors hp (gram_control H h hg) 0
  have he := projection_constant H h.sectors
    (fun i => powerAt_pos (hp i) 0) (fun i => by rw [powerAt_mul,zero_add])
    ht i j hn (fixes_input _ hi) (fixes_input _ hj)
  rw [← gram_range, ← Change.power_range (hp i), he, Change.power_range,gram_range]

end Route

end Holant.Pauli

