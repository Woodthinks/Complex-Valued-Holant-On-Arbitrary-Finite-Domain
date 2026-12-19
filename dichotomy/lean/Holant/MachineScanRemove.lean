import Holant.MachineScanPlace

/-! Removing multiplicities after reduction is equivalent to removing
them in the complex coordinates and then specializing the output. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Descent Multiplicity

variable {K X : Type} [Field K] {d : ℕ}

section
variable (v : Place K) (sep : Distinct K d)
include sep

theorem number {a : ℕ} (ha : a ≤ d) (hn : a ≠ 0) : (a : K) ≠ 0 := by
  intro e
  exact sep a ha 0 (Nat.zero_le _) hn (by simp [weight,e])

include v
theorem weights {a : ℕ} (ha : a ≤ d) : Scalar v (weight ℂ a) (weight K a) := by
  by_cases z : a = 0
  · subst a
    simpa [weight] using Scalar.nat v 0
  exact ((Scalar.nat v a).inv (number sep ha z)).pow 2

theorem differences {a b : ℕ} (ha : a ≤ d) (hb : b ≤ d) (ne : a ≠ b) :
    Scalar v (weight ℂ a - weight ℂ b)⁻¹ (weight K a - weight K b)⁻¹ :=
  ((weights v sep ha).sub (weights v sep hb)).inv (sub_ne_zero.mpr (sep a ha b hb ne))

theorem complex_distinct : Distinct ℂ d := by
  intro a ha b hb ne
  exact sub_ne_zero.mp (((weights v sep ha).sub (weights v sep hb)).source_ne
    (sub_ne_zero.mpr (sep a ha b hb ne)))

end

namespace Along
variable {v : Place K} [Fintype X] {A : Matrix X X ℂ} {B : Matrix X X K}
    (h : Along v A B) (sep : Distinct K d)
include h sep

theorem filtered {b : ℕ} (hb : b ≤ d) (s : List ℕ) (hs : ∀ a ∈ s, a ≤ d ∧ b ≠ a) :
    Along v (Multiplicity.filter A b s) (Multiplicity.filter B b s) := by
  induction s with
  | nil => exact h
  | cons a t ih =>
    obtain ⟨ha,hne⟩ := hs a List.mem_cons_self
    have e := ih fun c hc => hs c (List.mem_cons_of_mem _ hc)
    rw [Multiplicity.filter,Multiplicity.filter]
    exact ((((h.mul h).mul e).sub (e.smul (weights v sep ha))).smul
      (differences v sep hb ha hne))

theorem recovered : Along v (recover d A) (recover d B) := by
  apply Along.sum
  intro b
  apply Along.smul _ (Scalar.nat v b.val)
  refine h.filtered sep (Nat.le_of_lt_succ b.isLt) _ ?_
  intro a ha
  simp only [rest,Finset.mem_toList,Finset.mem_erase,Finset.mem_range] at ha
  exact ⟨Nat.le_of_lt_succ ha.2,Ne.symm ha.1⟩

end Along
end Holant.Oracle.Chart.Transfer
