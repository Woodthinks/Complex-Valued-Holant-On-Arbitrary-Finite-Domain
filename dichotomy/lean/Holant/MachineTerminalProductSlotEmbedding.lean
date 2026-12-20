import Holant.MachineTerminalJointGaugeAction

/-! A product frame acts on the unnormalized slot inclusion by its
single corresponding factor. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

omit [∀ i,Nonempty (A i)] in
theorem product_slotEmbedding (X Z : ∀ i,Matrix (A i) (A i) K)
    (inverse : ∀ i,X i * Z i = 1) (i : I) :
    stack (kron X) (kron Z) * slotEmbedding (A := A) i =
      slotEmbedding i * stack (X i) (Z i) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  let M : Matrix (A i) (A i) K := fun a b => f (a,b)
  have flatM : flat M = f := by funext ⟨a,b⟩; rfl
  rw [← flatM]
  calc
    _ = flat (kron X * slotMatrix i M * kron Z) := by
      rw [flat_stack,← slotEmbedding_flat,Matrix.mulVec_mulVec]
    _ = flat (slotMatrix i (X i * M * Z i)) := by rw [kron_slot_conjugate X Z inverse i]
    _ = slotEmbedding i *ᵥ flat (X i * M * Z i) := (slotEmbedding_flat i _).symm
    _ = _ := by rw [flat_stack,Matrix.mulVec_mulVec]

omit [∀ (i : I), Nonempty (A i)] in
/-- A diagonal depending on a single letter passes through the slot
inclusion as the corresponding diagonal on that letter. -/
theorem diagonal_slotEmbedding (i : I) (f g : A i → K) :
    stack (Matrix.diagonal (fun w : Word A => f (w i)))
        (Matrix.diagonal (fun w : Word A => g (w i))) * slotEmbedding (A := A) i =
      slotEmbedding i * stack (Matrix.diagonal f) (Matrix.diagonal g) := by
  have diagonalStack {T : Type} [DecidableEq T] (a b : T → K) :
      stack (Matrix.diagonal a) (Matrix.diagonal b) =
        Matrix.diagonal (fun z : T × T => a z.1 * b z.2) := by
    ext ⟨x,y⟩ ⟨z,w⟩
    by_cases hx : x = z <;> by_cases hy : y = w <;>
      simp [stack,hx,hy,Prod.mk.injEq]
  rw [diagonalStack,diagonalStack]
  ext ⟨x,y⟩ ⟨a,b⟩
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  simp only [slotEmbedding,binaryEmbedding,Matrix.submatrix_apply,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.piSplitAt,Equiv.coe_fn_mk,id_eq]
  by_cases h : (x i,y i) = (a,b) ∧
      (fun j : {j // j ≠ i} => x j.val) = (fun j : {j // j ≠ i} => y j.val)
  · have ha : x i = a := congrArg Prod.fst h.1
    have hb : y i = b := congrArg Prod.snd h.1
    simp [h,ha,hb]
  · simp only [ite_eq_right h,mul_zero,zero_mul]

end Holant.Oracle.Chart.JointFrame
