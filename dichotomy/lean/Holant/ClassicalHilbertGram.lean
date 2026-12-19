import Holant.ClassicalHistoryGram
import Holant.ClassicalHilbertJoint

/-!
# Slice Gram matrices on slots

The contraction of the unobserved output against its own adjoint
produces just the spectator dimension. Filtering therefore agrees
with compression up to a known nonzero factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Hilbert

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (C × D) ℂ}

def present (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) (R : Op (A × C)) :=
  expand (U ⊗ₖ V) (padded B D R)

omit [DecidableEq A] [DecidableEq C] in
theorem present_pos (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) {R : Op (A × C)}
    (hp : R.PosSemidef) : (present U V R).PosSemidef :=
  expand_pos _ (padded_positive hp)

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq C] in
theorem product (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) (K : Op A) (L : Op C) :
    present U V (K ⊗ₖ L) = Slot.action U K ⊗ₖ Slot.action V L := by
  rw [present,Slot.Array.padded_pair,expand_pair]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem net_sum {I : Type} [Fintype I] (F : I → Op (X × Y)) :
    network (∑ i, F i) = ∑ i, network (F i) := by
  ext x y
  simp only [network,Matrix.of_apply,Matrix.sum_apply]

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem net_prod (K : Op X) (L : Op Y) :
    network (K ⊗ₖ L) = vecMulVec (pack K) (pack L) := rfl

omit [Fintype X] [Fintype Y] in
theorem net (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ) (R : Op (A × C)) :
    network (present U V R) = raw U * network R * (raw V)ᵀ := by
  have he (p q : A × C) (z : ℂ) :
      Matrix.single p q z = Matrix.single p.1 q.1 z ⊗ₖ Matrix.single p.2 q.2 1 := by
    rw [Matrix.single_kronecker_single,mul_one]
  rw [Matrix.matrix_eq_sum_single R]
  simp only [present,Slot.Array.padded_sum,expand_sum,net_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [he,Slot.Array.padded_pair,expand_pair,net_prod,net_prod,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,← Matrix.mulVec_transpose,Matrix.transpose_transpose,applied,applied]
  rfl

theorem intertwine (hu : Uᴴ * U = 1) (K : Op A) :
    paired (Slot.action U K) (Slot.action U K) * raw U = raw U * paired K K := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨T,rfl⟩ := pack.surjective x
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,applied,paired_action,paired_action,
    applied,action_star,action_mul hu,action_mul hu]

theorem filter (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (R : Op (A × C)) (K : Op A) :
    History.filtered (present U V R) (Slot.action U K) =
      (Fintype.card D : ℂ) • expand (raw U) (History.filtered R K) := by
  have ht : (raw V)ᵀ * ((raw V)ᵀ)ᴴ = (Fintype.card D : ℂ) • 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,
      gram hv,Matrix.transpose_smul,Matrix.transpose_one]
  have ha : raw U * network R * (raw U * network R)ᴴ =
      expand (raw U) (network R * (network R)ᴴ) := by
    simp only [expand,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  unfold History.filtered
  rw [net,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (raw V)ᵀ,ht,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,ha,expand_scalar,expand_comp,
    intertwine hu,expand_comp]

end Slot.Hilbert

end Holant.Pauli

