import Holant.ScalarCoverSlotGlobal

/-! Simultaneously choosing the two physical representatives of a
registered letter. Projective changes cancel inside the conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {v n : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D : Fin n → Type} {K : Type} [Field K]
  [∀ e,Fintype (D e)] [∀ e,DecidableEq (D e)]

theorem slots_intertwine (H L : PortChanges K p D)
    (undo : ∀ a i,H a i * L a i = 1) (coherent : globalAction p H L)
    (P R : ∀ e,Matrix (D e) (D e) K) (inv : ∀ e,P e * R e = 1) :
    ∃ A B : ∀ e,Matrix (D e) (D e) K, (∀ e,(A e)ᵀ * B e = 1) ∧
      ∀ a i,into p (fun e => (B e)ᵀ) A a i =
        H a i * into p R P a i * L a i := by
  obtain ⟨U,V,uv,scale⟩ := slot_scalars p H L undo coherent
  let A := fun e => V e * P e * U e
  let B := fun e => (V e * R e * U e)ᵀ
  refine ⟨A,B,fun e => ?_,fun a i => ?_⟩
  · unfold A B
    rw [← Matrix.transpose_mul]
    have h : V e * R e * U e * (V e * P e * U e) = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U e),uv,Matrix.one_mul,← Matrix.mul_assoc (R e),
        mul_eq_one_comm.mp (inv e),Matrix.one_mul,mul_eq_one_comm.mp (uv e)]
    rw [h,Matrix.transpose_one]
  · have commute : into p (fun e => (B e)ᵀ) A a i * H a i = H a i * into p R P a i := by
      obtain ⟨t,eq⟩ := scale a i
      rw [eq,Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      by_cases side : (p ⟨a,i⟩).2 = true
      · simp only [into,side,ite_true,B,Matrix.transpose_transpose]
        rw [← Matrix.transpose_mul,← Matrix.transpose_mul]
        simp only [← Matrix.mul_assoc,uv,Matrix.one_mul]
      · simp only [into,side,Bool.false_eq_true,ite_false,A]
        rw [Matrix.mul_assoc,uv,Matrix.mul_one]
    rw [← commute,Matrix.mul_assoc,undo,Matrix.mul_one]

end Holant.Quadratic.Mixed.WeylNetwork
