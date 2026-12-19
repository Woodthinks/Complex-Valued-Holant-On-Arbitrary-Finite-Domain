import Holant.MachineRoutePoweredEmbedding

/-! A native pure or product return can be doubled before or after
inclusion into its physical rectangular spin corner. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X Y W₀ K : Type} [Field K] [Fintype Y]

theorem between_mul (U : Matrix X Y K) (V : Matrix Y X K) (W : Matrix Y W₀ K) (Q : Matrix W₀ Y K) :
    between U V * between W Q = between (U * W) (Q * V) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [between,Matrix.mul_apply,Matrix.of_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype X] [DecidableEq Y]

omit [Fintype Y] in
theorem between_reciprocal (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1) :
    between V U * between U V = 1 := by
  rw [between_mul,h]
  exact Pauli.Route.Coordinates.C_ident

theorem embedded_trace (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1) (A : MapOn Y K) :
    (embeddedMap U V A).trace = A.trace := by
  rw [embeddedMap,Matrix.trace_mul_comm,← Matrix.mul_assoc,between_reciprocal U V h,Matrix.one_mul]

omit [DecidableEq Y] in
theorem reframe_embedded [DecidableEq X] (a : Pauli.Route.Coordinates X K)
    (U : Matrix X Y K) (V : Matrix Y X K) (T : MapOn Y K) :
    a.reframe a (embeddedMap U V T) = embeddedMap (a.U * U) (V * a.V) T := by
  change between a.U a.V * (between U V * T * between V U) * between a.V a.U = _
  calc
    _ = (between a.U a.V * between U V) * T * (between V U * between a.V a.U) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [between_mul,between_mul,embeddedMap]

omit [DecidableEq Y] in
theorem reframe_double_corner [DecidableEq X] (a : Pauli.Route.Coordinates X K)
    (U : Matrix X Y K) (V : Matrix Y X K) (T : MapOn (Y × Y) K) :
    a.matrixLift.reframe a.matrixLift (embeddedMap (between U V) (between V U) T) =
      embeddedMap (between (a.U * U) (V * a.V)) (between (V * a.V) (a.U * U)) T := by
  rw [reframe_embedded]
  change embeddedMap (between a.U a.V * between U V) (between V U * between a.V a.U) T = _
  rw [between_mul,between_mul]

omit [Fintype X] [DecidableEq Y] in
theorem conjugation_embedded (U : Matrix X Y K) (V : Matrix Y X K) (A B : MapOn Y K) :
    C (embeddedMap U V A) (embeddedMap U V B) =
      embeddedMap (between U V) (between V U) (C A B) := by
  let J := between U V
  let H := between V U
  change between (embeddedMap U V A) (embeddedMap U V B) = between J H * between A B * between H J
  unfold embeddedMap
  rw [between_mul J H A B,between_mul (J*A) (B*H) H J,Matrix.mul_assoc J B H]

theorem reset_embedded (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1) (A B : MapOn Y K) :
    Z (embeddedMap U V A) (embeddedMap U V B) =
      embeddedMap (between U V) (between V U) (Z A B) := by
  let J := between U V
  let H := between V U
  have inv : H * J = 1 := between_reciprocal U V h
  have tr : (J * B * H).trace = B.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,inv,Matrix.one_mul]
  change Z (J * A * H) (J * B * H) = between J H * Z A B * between H J
  let R : Matrix ((X × X) × (X × X)) ((Y × Y) × (Y × Y)) K :=
    Matrix.of fun x y => (J * A * H) x.1 x.2 * B y.2 y.1 * B.trace⁻¹
  have first : between J H * Z A B = R := by
    ext x y
    simp only [R,Matrix.mul_apply,between,Matrix.of_apply,Z,Finset.sum_mul]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [first]
  let P := J * A * H
  ext x y
  change P x.1 x.2 * (J * B * H) y.2 y.1 * (J * B * H).trace⁻¹ = _
  rw [tr]
  change P x.1 x.2 * (J * B * H) y.2 y.1 * B.trace⁻¹ =
    ∑ i : (Y × Y) × (Y × Y), (P x.1 x.2 * B i.2 i.1 * B.trace⁻¹) * (H i.1 y.1 * J y.2 i.2)
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Holant.Oracle.Chart.Transfer
