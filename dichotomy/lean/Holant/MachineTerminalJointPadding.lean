import Holant.MachineTerminalJointSearch

/-! The zero code of a padded slot represents a one-dimensional factor.
Its missing observable is recovered from the sector projector, without
choosing a second frame for routing. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical Kronecker
variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)]

theorem singleton_slot (i : I) [Unique (A i)] :
    canonicalSlot (A:=A) (K:=K) i = (Fintype.card (Rest A i) : K)⁻¹ •
      vecMulVec (flat (1 : Matrix (Word A) (Word A) K)) (flat (1 : Matrix (Word A) (Word A) K)) := by
  let _ : Unique (A i × A i) := ⟨⟨(default,default)⟩,fun _ => Subsingleton.elim _ _⟩
  have he (x : Word A × Word A) (a : A i × A i) :
      slotEmbedding (A:=A) (K:=K) i x a = flat (1 : Matrix (Word A) (Word A) K) x := by
    have hs : (1 : Matrix (A i) (A i) K) a.1 a.2 = 1 := by
      rw [Subsingleton.elim a.1 a.2, Matrix.one_apply_eq]
    have h := congrFun (slotEmbedding_flat (A:=A) i (1 : Matrix (A i) (A i) K)) x
    have hu : slotMatrix (A:=A) i (1 : Matrix (A i) (A i) K) = 1 := by
      rw [slotMatrix,Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    rw [hu] at h
    change (∑ t : A i × A i,slotEmbedding (A:=A) i x t *
      (1 : Matrix (A i) (A i) K) t.1 t.2) = _ at h
    rw [Fintype.sum_unique,Subsingleton.elim (default : A i × A i) a,hs,mul_one] at h
    exact h
  ext x y
  rw [canonicalSlot,slotReadback,Matrix.mul_smul]
  simp only [Matrix.mul_apply,Matrix.smul_apply,
    Fintype.sum_unique,Matrix.transpose_apply,he,Matrix.vecMulVec_apply]

omit [Fintype D] in
theorem scalar_axis (U : Matrix D (Word A) K) (V : Matrix (Word A) D K)
    (i : I) [Unique (A i)] :
    stack U V * canonicalSlot (A:=A) i * stack V U =
      (Fintype.card (Rest A i) : K)⁻¹ • vecMulVec (flat (U * V)) (flat ((U * V)ᵀ)) := by
  have t : (stack V U)ᵀ = stack Vᵀ Uᵀ := by
    ext ⟨a,b⟩ ⟨x,y⟩
    rfl
  rw [singleton_slot,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose,t,← flat_stack,← flat_stack,Matrix.mul_one,Matrix.mul_one,
    Matrix.transpose_mul]

variable {d : ℕ} {s : Shape I d} {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
    {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}

def complete (s : Shape I d) (P : Matrix D D K) (Q : I → Matrix (D × D) (D × D) K) (i : I) :=
  if (s i).val = 0 then (Fintype.card (Rest (ShapeLetter s) i) : K)⁻¹ •
    vecMulVec (flat P) (flat Pᵀ) else Q i

theorem Fits.complete (h : Fits P Q (shapeSlot s) U V) :
    Fits P (JointFrame.complete s P Q) canonicalSlot U V := by
  refine ⟨h.project,h.inverse,fun i => ?_⟩
  unfold JointFrame.complete
  split
  · rename_i hi
    let _ : Unique (ShapeLetter s i) := by
      unfold ShapeLetter
      rw [hi]
      exact inferInstanceAs (Unique (Fin 1))
    rw [scalar_axis,h.project]
  · rename_i hi
    simpa only [shapeSlot,ite_eq_right hi] using h.slots i

end Holant.Oracle.Chart.JointFrame
