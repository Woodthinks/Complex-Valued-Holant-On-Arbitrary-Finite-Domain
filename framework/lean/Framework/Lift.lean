import Framework.Visible
import Holant.ResidueIdempotent
import Mathlib.Tactic.NoncommRing

/-! Lifting a visible unit and reading off its dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Framework.Visible
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Submodule ℂ (Matrix ι ι ℂ)} {E : Matrix ι ι ℂ}

/-- The integral polynomial 3X² − 2X³ uses no constant term. -/
def step (X : Matrix ι ι ℂ) := (X^2 + X^2 + X^2) - (X^3 + X^3)

theorem Represents.step_rep (h : Represents J E) (m : ClosedMul J) :
    Represents J (step E) := by
  have a : Represents J (E^2) := by rw [pow_two]; exact h.mul h m
  have b : Represents J (E^3) := by rw [pow_succ]; exact a.mul h m
  refine ⟨J.sub_mem (J.add_mem (J.add_mem a.mem a.mem) a.mem) (J.add_mem b.mem b.mem), ?_⟩
  intro x hx
  simp only [step, sub_mul, add_mul, trace_sub, trace_add, a.pair _ hx, b.pair _ hx]
  abel

private theorem step_error (n : ℕ) (he : (E*E-E)^(2*n) = 0) :
    (step E * step E - step E)^n = 0 := by
  let z := E*E-E
  have eq : step E * step E - step E = z^2 * ((z+z+z+z)-(1+1+1)) := by
    unfold step z
    noncomm_ring
  have c := Commute.refl z
  have u := Commute.one_right z
  have g := (((c.add_right c).add_right c).add_right c).sub_right ((u.add_right u).add_right u)
  rw [eq, (g.pow_left 2).mul_pow, ← pow_mul, show z ^ (2*n) = 0 from he, zero_mul]

private theorem lift_aux (m : ClosedMul J) (n : ℕ) (h : Represents J E)
    (he : (E*E-E)^(2^n) = 0) :
    ∃ P, Represents J P ∧ P*P=P ∧ (Eᵀ = E → Pᵀ = P) := by
  induction n generalizing E with
  | zero =>
    rw [pow_zero, pow_one, sub_eq_zero] at he
    exact ⟨E,h,he,id⟩
  | succ n ih =>
    rw [pow_succ'] at he
    obtain ⟨P,hP,h2,hs⟩ := ih (h.step_rep m) (step_error _ he)
    exact ⟨P,hP,h2,fun ht => hs (by simp only [step, transpose_sub, transpose_add,
      transpose_pow, ht])⟩

/-- Lift the quotient unit inside the original ideal, preserving symmetry
when present. No semisimplicity or closed orbit hypothesis is needed. -/
theorem Represents.lift (h : Represents J E) (m : ClosedMul J) :
    ∃ P, Represents J P ∧ P*P=P ∧ (Eᵀ = E → Pᵀ = P) := by
  obtain ⟨n, hn⟩ := radical_nilpotent m (h.left m h.mem)
  exact lift_aux m n h (pow_eq_zero_of_le (Nat.lt_two_pow_self.le) hn)

theorem projector (m : ClosedMul J) (tr : ∀ x ∈ J, xᵀ ∈ J) :
    ∃ P, Represents J P ∧ P*P=P ∧ Pᵀ = P := by
  obtain ⟨E,h,ht⟩ := exists_symmetric_representative m tr
  obtain ⟨P,hP,h2,hs⟩ := h.lift m
  exact ⟨P,hP,h2,hs ht⟩

theorem Represents.dimension (h : Represents J E) (m : ClosedMul J) :
    ∃ n : ℕ, n ≤ Fintype.card ι ∧ trace E = (n : ℂ) := by
  obtain ⟨P,hP,h2,_⟩ := h.lift m
  exact ⟨P.rank, P.rank_le_card_width,
    (h.unique_trace hP).trans (Oracle.Chart.idempotent_trace P h2)⟩

theorem Represents.full (h : Represents J E) (m : ClosedMul J)
    (ht : trace E = (Fintype.card ι : ℂ)) : 1 ∈ J := by
  obtain ⟨P,hP,h2,_⟩ := h.lift m
  have h0 : 1 - P = 0 := by
    apply idempotent_of_trace_zero
    · change (1-P)*(1-P) = 1-P
      rw [sub_mul, one_mul, mul_sub, mul_one, h2, sub_self, sub_zero]
    · rw [trace_sub, ← h.unique_trace hP, ht, trace_one, sub_self]
  exact (sub_eq_zero.mp h0).symm ▸ hP.mem

end Holant.Framework.Visible
