import Framework.Stable
import Framework.Factor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The stable projector has exactly the rank of the dimension-th power. The proof also gives a uniform nilpotence test. -/
set_option autoImplicit false
set_option maxHeartbeats 1230000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Module Chain
variable {D : Type} [Fintype D] [DecidableEq D]

theorem stable_min (A : Matrix D D ℂ) (n : ℕ) :
    (A^Fintype.card D).rank ≤ (A^n).rank := by
  have q := Module.End.ker_pow_le_ker_pow_finrank A.toLin' n
  rw [finrank_pi,← Matrix.toLin'_pow,← Matrix.toLin'_pow] at q
  have l := Submodule.finrank_mono q
  have a := (A^n).toLin'.finrank_range_add_finrank_ker
  have b := (A^Fintype.card D).toLin'.finrank_range_add_finrank_ker
  change finrank ℂ (A^Fintype.card D).toLin'.range ≤ finrank ℂ (A^n).toLin'.range
  omega

theorem nil_iff (A : Matrix D D ℂ) :
    IsNilpotent A ↔ (A^Fintype.card D).rank=0 := by
  constructor
  · rintro ⟨n,z⟩
    apply Nat.eq_zero_of_le_zero
    exact (stable_min A n).trans ((Rank.zero_iff _).mpr z).le
  exact fun h => ⟨_,(Rank.zero_iff _).mp h⟩

theorem stable_rank {A U : Matrix D D ℂ} {n : ℕ} (h : Stable A U n) :
    (U*A).rank=(A^Fintype.card D).rank := by
  have t : IsIdempotentElem (U*A) := h.idempotent
  have z := t.pow_succ_eq (Fintype.card D)
  rw [h.comm.mul_pow,pow_succ A] at z
  apply le_antisymm
  · rw [← z]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  have a := Matrix.rank_mul_le_left (U*A) (A^n)
  rw [h.acts le_rfl] at a
  exact (stable_min A n).trans a

theorem halves {P : Matrix D D ℂ} (p : IsIdempotentElem P) :
    P.rank+(1-P).rank=Fintype.card D := by
  apply le_antisymm (Matrix.rank_add_rank_le_card_of_mul_eq_zero p.mul_one_sub_self)
  have l : P.toLin'.ker ≤ (1-P).toLin'.range := by
    intro x h
    refine ⟨x,?_⟩
    rw [LinearMap.mem_ker] at h
    rw [map_sub,LinearMap.sub_apply,h,sub_zero,Matrix.toLin'_one,LinearMap.id_apply]
  have u := P.toLin'.finrank_range_add_finrank_ker
  rw [finrank_pi] at u
  exact u.ge.trans (Nat.add_le_add_left (Submodule.finrank_mono l) _)

end Holant.Framework.Sliding
