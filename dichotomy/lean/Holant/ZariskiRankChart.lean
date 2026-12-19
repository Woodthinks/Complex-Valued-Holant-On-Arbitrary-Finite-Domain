import Holant.RankStratum
import Holant.ZariskiPath

/-! Density of simultaneous exact-rank strata in polynomial charts. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Set

variable {I J L : Type}

theorem rank_test_at {X : Type} [Fintype X] [DecidableEq X]
    {M : (J → ℂ) → Matrix X X ℂ} (hM : ∀ i j, Regular (fun x => M x i j))
    {y : J → ℂ} {n : ℕ} (hy : n ≤ (M y).rank) :
    ∃ g : (J → ℂ) → ℂ, Regular g ∧ g y ≠ 0 ∧ ∀ x, g x ≠ 0 → n ≤ (M x).rank := by
  cases n with
  | zero => exact ⟨fun _ => 1, Regular.const 1, one_ne_zero, fun _ _ => Nat.zero_le _⟩
  | succ k =>
    have h : y ∉ hull {z | (M z).rank ≤ k} := by
      rw [rank_sublevel_hull hM]
      exact fun hz => (Nat.not_succ_le_self k) (hy.trans hz)
    change ¬(∀ P : MvPolynomial J ℂ,
      (∀ z, (M z).rank ≤ k → MvPolynomial.eval z P = 0) → MvPolynomial.eval y P = 0) at h
    push Not at h
    obtain ⟨P, hP, hp⟩ := h
    refine ⟨fun x => MvPolynomial.eval x P, ⟨P, fun _ => rfl⟩, hp, fun x hx => ?_⟩
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hz => hx (hP x hz))

variable [Fintype L] {X : L → Type} [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
  {f : (I → ℂ) → J → ℂ} {M : ∀ l, (J → ℂ) → Matrix (X l) (X l) ℂ} {r : L → ℕ}

/-- The simultaneous exact-rank stratum is dense in a polynomial chart
when the chart admits a point attaining all the rank bounds. -/
theorem closure_rank_stratum_polynomial_image (hf : ∀ j, Regular (fun x => f x j))
    (hM : ∀ l i j, Regular (fun x => M l x i j))
    (hbound : ∀ l x, (M l (f x)).rank ≤ r l) (hmax : ∃ x, ∀ l, (M l (f x)).rank = r l) :
    closure {y | y ∈ range f ∧ ∀ l, (M l y).rank = r l} = closure (range f) := by
  obtain ⟨x₀, hx₀⟩ := hmax
  choose g hg hne hl using fun l => rank_test_at (hM l) (hx₀ l).ge
  let Q (y : J → ℂ) : ℂ := ∏ l, g l y
  have hQ : Regular Q := Regular.prod hg
  have hQ₀ : Q (f x₀) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ => hne l)
  apply (closure_mono fun _ hy => hy.1).antisymm
  rw [← closure_restrict_polynomial_image hf hQ ⟨x₀, hQ₀⟩]
  apply closure_mono
  rintro y ⟨⟨x, rfl⟩, hy⟩
  refine ⟨mem_range_self _, fun l => le_antisymm (hbound l x) ?_⟩
  exact hl l _ (Finset.prod_ne_zero_iff.mp hy l (Finset.mem_univ _))

theorem closure_eq_hull_rank_stratum_polynomial_image
    (hf : ∀ j, Regular (fun x => f x j)) (halg : hull (range f) = range f)
    (hM : ∀ l i j, Regular (fun x => M l x i j))
    (hbound : ∀ l x, (M l (f x)).rank ≤ r l) (hmax : ∃ x, ∀ l, (M l (f x)).rank = r l) :
    closure {y | y ∈ range f ∧ ∀ l, (M l y).rank = r l} =
      hull {y | y ∈ range f ∧ ∀ l, (M l y).rank = r l} := by
  apply (closure_minimal (subset_hull _) (hull_closed _)).antisymm
  have h := hull_mono (S := {y | y ∈ range f ∧ ∀ l, (M l y).rank = r l}) (T := range f)
    (fun _ hy => hy.1)
  rw [halg] at h
  rw [closure_rank_stratum_polynomial_image hf hM hbound hmax]
  exact h.trans subset_closure

end Holant.Interpolation
