import Holant.ClassicalLiftBridge

/-! Tracing an embedded loop map over its dual matrix wire gives the
coefficient operator on the ordinary physical wire, with identity on
the spectators. This reads the physical return from the matrix-space
power used in the common-period construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert

open Matrix Holant.Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] (U : Matrix X (A × B) ℂ)

theorem left_outer (M N : Op X) :
    left (vecMulVec (pack M) (star (pack N))) = M * Nᴴ := by
  ext i j
  rfl

theorem left_expand_raw (hu : Uᴴ * U = 1) (T : Op (A × A)) :
    left (expand (raw U) T) = Slot.action U (left T) := by
  have ee (M N : Op A) :
      expand (raw U) (vecMulVec (pack M) (star (pack N))) =
        vecMulVec (pack (Slot.action U M)) (star (pack (Slot.action U N))) := by
    rw [expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,applied,applied]
  have eu (p : A × A) : pack (Splitting.unit p) = Pi.single p 1 := by
    ext ⟨x,y⟩
    change Matrix.single p.1 p.2 (1 : ℂ) x y = _
    obtain ⟨a,b⟩ := p
    simp [Matrix.single_apply,Pi.single_apply,ite_and,eq_comm]
  have es (q : A × A) : star (Pi.single q 1 : A × A → ℂ) = Pi.single q 1 := by
    funext p
    by_cases h : p = q <;> simp [h]
  have eo (p q : A × A) :
      Matrix.single p q (1 : ℂ) =
        vecMulVec (pack (Splitting.unit p)) (star (pack (Splitting.unit q))) := by
    rw [eu,eu,es,Matrix.single_eq_single_vecMulVec_single]
  rw [Matrix.matrix_eq_sum_single T]
  simp only [expand_sum,left_sum,map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hc : Matrix.single p q (T p q) = T p q • Matrix.single p q (1 : ℂ) := by
    ext z w
    simp [Matrix.single_apply,mul_ite]
  rw [hc,expand_scalar,left_smul,left_smul,map_smul,eo,ee,left_outer,left_outer,
    action_star,action_mul hu]

theorem left_expand_lift (hu : Uᴴ * U = 1) (T : Op (A × A)) :
    left (expand (lift U) T) =
      (factor B * factor B) • Slot.action U (left T) := by
  simp only [lift,expand,Matrix.conjTranspose_smul,real,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,left_smul]
  rw [← expand,left_expand_raw U hu]

theorem left_adjointAction {M : Op A} (hu : Uᴴ * U = 1) :
    left (expand (lift U) (Slot.Toral.adjointAction M)) =
      (factor B * factor B * (Slot.Toral.normFactor M)⁻¹ * star M.trace) • Slot.action U M := by
  rw [left_expand_lift U hu,Slot.Toral.adjointAction,left_smul,paired,left_tensor]
  simp only [Matrix.trace_transpose, Matrix.trace_conjTranspose,map_smul,smul_smul,mul_assoc]

theorem left_adjointAction_nonzero {M : Op A} [Nonempty A] [Nonempty B]
    (hu : Uᴴ * U = 1) (hM : Slot.Toral.Proportional M) (ht : M.trace ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ left (expand (lift U) (Slot.Toral.adjointAction M)) =
      c • Slot.action U M := by
  refine ⟨_,mul_ne_zero ?_ (star_ne_zero.mpr ht),left_adjointAction U hu⟩
  exact mul_ne_zero (mul_ne_zero (pos (B := B)).ne' (pos (B := B)).ne')
    (inv_ne_zero hM.factor.1.ne')

open Holant.Cook.Directed

theorem ordinary_return {C D J : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [Fintype J] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {A' B' : J → Type}
    [∀ j, Fintype (A' j)] [∀ j, DecidableEq (A' j)] [∀ j, Fintype (B' j)] [∀ j, DecidableEq (B' j)]
    (P : Placement C D X) (V : ∀ j, Matrix X (A' j × B' j) ℂ)
    (M : ∀ j, Op (A' j)) (z : J → ℂ) (hV : ∀ j, (V j)ᴴ * V j = 1)
    (h : (Physical.matrices P).Allows S
      (∑ j, z j • expand (lift (V j)) (Slot.Toral.adjointAction (M j)))) :
    P.Allows S (∑ j, (z j * (factor (B' j) * factor (B' j) * (Slot.Toral.normFactor (M j))⁻¹ *
      star (M j).trace)) • Slot.action (V j) (M j)) := by
  have ht := h.left
  simp only [left_sum,left_smul,left_adjointAction _ (hV _),smul_smul] at ht
  exact ht

end Holant.Pauli.Slot.Hilbert
