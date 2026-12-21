import Framework.Gram
import Mathlib.Tactic.FieldSimp

/-! Symmetric compression over the complex numbers. The pairing here is
bilinear, so the inverse on the reached space is a transpose, not a star. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Framework.Visible
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem pivot (h : P*P=P) (t : Pᵀ=P) (e : trace P ≠ 0) :
    ∃ x, P *ᵥ x = x ∧ x ⬝ᵥ x = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  change P i i ≠ 0 at hi
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (P i i)⁻¹ (by decide : 0 < 2)
  let u : ι → ℂ := fun j => P j i
  have hu : P *ᵥ u = u := funext fun j => congrFun (congrFun h j) i
  have dot : u ⬝ᵥ u = P i i := by
    change (Pᵀ * P) i i = _
    rw [t,h]
  refine ⟨a • u,by rw [mulVec_smul,hu],?_⟩
  rw [smul_dotProduct, dotProduct_smul, dot, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, ha, inv_mul_cancel₀ hi]

private theorem decompose (h : P*P=P) (t : Pᵀ=P) (n : ℕ) (e : trace P = (n : ℂ)) :
    ∃ U : Matrix ι (Fin n) ℂ, U*Uᵀ=P := by
  induction n generalizing P with
  | zero =>
    have hp := idempotent_of_trace_zero (E := P) h (by simpa using e)
    exact ⟨0, by simp [hp]⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := pivot h t (by rw [e]; exact_mod_cast Nat.succ_ne_zero n)
    let R := vecMulVec x x
    have hr : R*R=R := by unfold R; rw [vecMulVec_mul_vecMulVec,he,one_smul]
    have rt : Rᵀ=R := by rw [transpose_vecMulVec]
    have a : P*R=R := by unfold R; rw [mul_vecMulVec,hx]
    have b : R*P=R := by unfold R; rw [vecMulVec_mul,← mulVec_transpose,t,hx]
    have hq : (P-R)*(P-R)=P-R := by
      rw [sub_mul, mul_sub, h, a, mul_sub, b, hr, sub_self, sub_zero]
    have tq : (P-R)ᵀ=P-R := by rw [transpose_sub,t,rt]
    have eq : trace (P-R) = (n : ℂ) := by
      rw [trace_sub, e, trace_vecMulVec, he, Nat.cast_succ, add_sub_cancel_right]
    obtain ⟨U,hu⟩ := ih hq tq eq
    let W : Matrix ι (Fin (n+1)) ℂ := Matrix.of fun i => Fin.cons (x i) (U i)
    refine ⟨W, ?_⟩
    calc W*Wᵀ = R + U*Uᵀ := by
           ext i j
           rw [Matrix.mul_apply, Fin.sum_univ_succ]
           simp [W,R,Matrix.mul_apply,vecMulVec]
         _ = P := by rw [hu,add_sub_cancel]

/-- The factor in a minimal symmetric factorization of a projector is
automatically an isometry for the bilinear metric. -/
theorem orthogonal_factor (h : P*P=P) (t : Pᵀ=P) :
    ∃ U : Matrix ι (Fin P.rank) ℂ, U*Uᵀ=P ∧ Uᵀ*U=1 := by
  obtain ⟨U,hu⟩ := decompose h t P.rank (Oracle.Chart.idempotent_trace P h)
  let B := Uᵀ * U
  have z : B*B = Uᵀ*P*U := by unfold B; rw [Matrix.mul_assoc,← Matrix.mul_assoc U,hu,
    Matrix.mul_assoc]
  have g : B*B*B = B*B := by
    rw [z]
    unfold B
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ P U, Matrix.mul_assoc Uᵀ (P*U),
      Matrix.mul_assoc P U,hu,h, Matrix.mul_assoc]
  have i : (B*B)*(B*B)=B*B := by rw [← mul_assoc,g,g]
  have w : trace (B*B) = trace (1 : Matrix (Fin P.rank) (Fin P.rank) ℂ) := by
    rw [z, trace_mul_cycle, hu,h, Oracle.Chart.idempotent_trace P h,trace_one,
      Fintype.card_fin]
  have k : (1 : Matrix (Fin P.rank) (Fin P.rank) ℂ) - B*B = 0 := by
    apply idempotent_of_trace_zero
    · change (1-B*B)*(1-B*B)=1-B*B
      rw [sub_mul,one_mul,mul_sub,mul_one,i,sub_self,sub_zero]
    · rw [trace_sub,w,sub_self]
  rw [← sub_eq_zero.mp k,one_mul] at g
  exact ⟨U,hu,g⟩

theorem compressed_dimension {J : Submodule ℂ (Matrix ι ι ℂ)}
    (m : ClosedMul J) (tr : ∀ x ∈ J, xᵀ ∈ J) :
    ∃ (n : ℕ) (U : Matrix ι (Fin n) ℂ),
      Uᵀ*U=1 ∧ Represents J (U*Uᵀ) ∧ n ≤ Fintype.card ι := by
  obtain ⟨P,hp,hi,ht⟩ := projector m tr
  obtain ⟨U,hU,htU⟩ := orthogonal_factor hi ht
  exact ⟨P.rank,U,htU,by rwa [hU],P.rank_le_card_width⟩

end Holant.Framework.Visible
