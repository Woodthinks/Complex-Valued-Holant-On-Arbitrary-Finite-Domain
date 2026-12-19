import Holant.ClassicalCommutator
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finite.Perm

/-!
# A finite projective exponent on registered positions

An invertible matrix preserving a recovered Pauli basis up to scalars
acts by a permutation of its lines. A power fixes each line. Taking
determinants then bounds every residual multiplier by the dimension.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Channel Matrix
open scoped Classical

namespace Projective

variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G]
  {T : Projective X G} {A : Op X}

def Preserves (T : Projective X G) (A : Op X) : Prop :=
  ∃ σ : Equiv.Perm G, ∀ i, ∃ c : ℂ, A * T.U i = c • (T.U (σ i) * A)

theorem iterate {σ : Equiv.Perm G} (h : ∀ i, ∃ c : ℂ, A * T.U i = c • (T.U (σ i) * A))
    (n : ℕ) (i : G) : ∃ c : ℂ, A ^ n * T.U i = c • (T.U ((σ ^ n) i) * A ^ n) := by
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := h ((σ ^ n) i)
    use c*d
    rw [pow_succ' A,pow_succ' σ,Equiv.Perm.mul_apply,Matrix.mul_assoc,hc,
      Matrix.mul_smul,← Matrix.mul_assoc,hd,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]

theorem fixed_power (h : T.Preserves A) {n : ℕ} (hn : (Fintype.card G).factorial ∣ n)
    (i : G) : ∃ c : ℂ, A ^ n * T.U i = c • (T.U i * A ^ n) := by
  obtain ⟨σ,he⟩ := h
  have hp : σ ^ n = 1 := by
    obtain ⟨k,hk⟩ := hn
    rw [hk,← Nat.card_eq_fintype_card,← Nat.card_perm,pow_mul,pow_card_eq_one',one_pow]
  simpa only [hp,Equiv.Perm.one_apply] using iterate he n i

theorem scalar_commute {A B : Op X} {c : ℂ} (he : A*B = c • (B*A)) (n : ℕ) :
    A ^ n * B = (c ^ n) • (B * A ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_assoc,he,Matrix.mul_smul,← Matrix.mul_assoc,ih,
      Matrix.smul_mul,smul_smul,pow_succ' c,Matrix.mul_assoc]

theorem kernel {A B : Op X} {c : ℂ} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (he : A*B = c • (B*A)) :
    B * A ^ Fintype.card X = A ^ Fintype.card X * B := by
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_mul,mul_comm A.det] at hh
  have hc : c ^ Fintype.card X = 1 :=
    mul_right_cancel₀ (mul_ne_zero hb ha) (hh.symm.trans (one_mul _).symm)
  rw [scalar_commute he,hc,one_smul]

theorem Preserves.scalar [Nonempty X] (h : T.Preserves A) (ha : A.det ≠ 0)
    {n : ℕ} (hn : (Fintype.card G).factorial ∣ n) :
    ∃ c : ℂ, A ^ (n * Fintype.card X) = c • (1 : Op X) := by
  rw [pow_mul]
  apply central_scalar
  apply T.central
  intro i
  obtain ⟨c,hc⟩ := fixed_power h hn i
  have hu := congrArg Matrix.det (T.unit i)
  rw [Matrix.det_mul,Matrix.det_one] at hu
  exact kernel (by rw [Matrix.det_pow]; exact pow_ne_zero _ ha) (right_ne_zero_of_mul_eq_one hu) hc

theorem Preserves.uniform [Nonempty X] (h : T.Preserves A) (ha : A.det ≠ 0)
    {d : ℕ} (hx : Fintype.card X ≤ d) (hg : Fintype.card G ≤ d^2) :
    ∃ c : ℂ, A ^ ((d^2).factorial * d.factorial) = c • (1 : Op X) := by
  obtain ⟨c,hc⟩ := h.scalar ha (Nat.factorial_dvd_factorial hg)
  obtain ⟨k,hk⟩ := Nat.dvd_factorial Fintype.card_pos hx
  exact ⟨c^k,by rw [hk,← Nat.mul_assoc,pow_mul _ _ k,hc,smul_pow,one_pow]⟩

end Projective

end Holant.Pauli

