import Holant.ClassicalUniformPrefixPortLift
import Holant.ClassicalUniformPrefixValue

/-! Tracing both copies of the other ports multiplies every center
component by one and the same nonzero spectator norm. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A B C : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
  (e : X × Y ≃ Z) (U : Matrix Z (A × B) ℂ) (V : Matrix X (A × C) ℂ) (R : Op Y)


def portRead (M : Op ((Z × Z) × (Z × Z))) : Op ((X × X) × (X × X)) :=
  left (M.submatrix (matrixIndex (matrixIndex e)) (matrixIndex (matrixIndex e)))

omit [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem portRead_positive {M : Op ((Z × Z) × (Z × Z))} (positive : M.PosSemidef) :
    (portRead e M).PosSemidef := left_pos (positive.submatrix _)

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem portRead_zero : portRead e 0 = 0 := by
  ext i j
  simp [portRead,left]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem portRead_smul (c : ℂ) (M : Op ((Z × Z) × (Z × Z))) :
    portRead e (c • M) = c • portRead e M := by
  rw [portRead,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,left_smul]
  rfl

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem portRead_sum {I : Type} [Fintype I] (M : I → Op ((Z × Z) × (Z × Z))) :
    portRead e (∑ i,M i) = ∑ i,portRead e (M i) := by
  ext i j
  simp only [portRead,left,Matrix.submatrix_apply,Matrix.of_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem portRead_outer (M : Op (Z × Z)) (N : Op (X × X)) (T : Op (Y × Y))
    (shape : M.submatrix (matrixIndex e) (matrixIndex e) = N ⊗ₖ T) :
    portRead e (outer M) = trace (outer T) • outer N := by
  have split : (outer M).submatrix (matrixIndex (matrixIndex e)) (matrixIndex (matrixIndex e)) =
      outer N ⊗ₖ outer T := by
    ext ⟨⟨x,y⟩,⟨u,v⟩⟩ ⟨⟨x',y'⟩,⟨u',v'⟩⟩
    change M (matrixIndex e (x,u)) (matrixIndex e (y,v)) *
        star (M (matrixIndex e (x',u')) (matrixIndex e (y',v'))) =
      N x y * star (N x' y') * (T u v * star (T u' v'))
    have matter (p q : (X × X) × (Y × Y)) : M (matrixIndex e p) (matrixIndex e q) =
        N p.1 q.1 * T p.2 q.2 := congrFun (congrFun shape p) q
    rw [matter,matter,star_mul']
    dsimp only
    ring
  rw [portRead,split,left_tensor]

omit [DecidableEq Y] in
theorem outer_trace_ne {T : Op (Y × Y)} (live : T ≠ 0) : trace (outer T) ≠ 0 := by
  rw [outer,Matrix.trace_vecMulVec,dotProduct_comm]
  exact dotProduct_star_self_eq_zero.not.mpr (pack.map_ne_zero_iff.mpr live)

variable (action : ∀ A₀, (Slot.action U A₀).submatrix e e = Slot.action V A₀ ⊗ₖ R)
include action in
omit [Nonempty A] [Nonempty B] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem portRead_scalar :
    portRead e (scalarSlotCenter U) = trace (outer (portSpectator B C R)) • scalarSlotCenter V := by
  rw [scalarSlotCenter,portRead_smul,portRead_outer e _ _ _ (port_space e U V R action),
    scalarSlotCenter,smul_comm]

include action in
omit [Nonempty A] [Nonempty B] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem portRead_packet {n : ℕ} [AddCommGroup (Fin n)] (T : Projective A (Fin n)) :
    portRead e (∑ i,outer (packetLine U T i)) =
      trace (outer (portSpectator B C R)) • ∑ i,outer (packetLine V T i) := by
  rw [portRead_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact portRead_outer e _ _ _ (port_lift_expand e U V R action (T.lineProjector i))

end Holant.Pauli.Slot.Hilbert
