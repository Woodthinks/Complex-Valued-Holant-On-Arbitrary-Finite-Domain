import Holant.ChannelFlagReachable
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas

/-! A unitriangular change has odd prime-power order in odd characteristic.
The exponent depends only on the carrier size and the characteristic. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {K X Y : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {u : X → ℝ} {v : Y → ℝ}


def below (u : X → ℝ) (i : X) := univ.filter (fun j => u j < u i)

omit [DecidableEq X] in
theorem below_lt {i j : X} (h : u i < u j) : (below u i).card < (below u j).card := by
  apply Finset.card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ k,lt_trans (mem_filter.mp hk).2 h⟩,?_⟩
  intro he
  exact (lt_irrefl _) (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i,h⟩))).2

variable {M : Matrix X X K}

omit [Fintype X] in
theorem Near.strict (h : Near u M) (i j : X) (hn : (M - 1) i j ≠ 0) : u i < u j := by
  have he : u i ≠ u j := by
    intro he
    have e := congrFun (congrFun h.2 i) j
    simp only [grade,Matrix.of_apply,he,ite_true] at e
    exact hn (by rw [Matrix.sub_apply,e,sub_self])
  exact (h.1 i j (fun hz => hn (by rw [Matrix.sub_apply,hz,Matrix.one_apply_ne
    (fun e => he (congrArg u e)),sub_self]))).lt_of_ne he

theorem Near.length (h : Near u M) (n : ℕ) (i j : X)
    (hn : ((M - 1)^n) i j ≠ 0) : (below u i).card + n ≤ (below u j).card := by
  induction n generalizing i j with
  | zero =>
    by_cases he : i = j
    · subst j; simp
    exact (hn (by rw [pow_zero,Matrix.one_apply_ne he])).elim
  | succ t ih =>
    rw [pow_succ] at hn
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact Nat.le_trans (Nat.succ_le_succ (ih i k (left_ne_zero_of_mul hk)))
      (below_lt (h.strict k j (right_ne_zero_of_mul hk)))

theorem Near.torsion (h : Near u M) (p : ℕ) [CharP K p] (hp : p.Prime) :
    M ^ p ^ Fintype.card X = 1 := by
  cases isEmpty_or_nonempty X with
  | inl => exact Subsingleton.elim _ _
  | inr =>
    let _ : Fact (p.Prime) := ⟨hp⟩
    have hn : (M - 1) ^ p ^ Fintype.card X = 0 := by
      ext i j
      by_contra hne
      have he := (h.length _ i j hne).trans (Finset.card_le_univ _)
      have hl : Fintype.card X < p ^ Fintype.card X :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
      exact (not_lt.mpr (le_trans (Nat.le_add_left _ _) he)) hl
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _),one_pow,sub_eq_zero] at hn
    exact hn

end Holant.Channel.Filtration.Link
