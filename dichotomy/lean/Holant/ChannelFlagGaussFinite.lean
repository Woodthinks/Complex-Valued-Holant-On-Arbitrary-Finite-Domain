import Holant.ChannelFlagGaussUnits

/-! The prime threshold depends only on the chosen finite menu and the transcendence basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Descent.Place
open Finset
open scoped Classical
variable {ι k : Type} {x : ι → ℂ} [Field k] {v : Place k} {p : ℕ}

open Polynomial

theorem scalar_limit (hx : IsTranscendenceBasis ℤ x) (z : ℂ) :
    ∃ n : ℕ,∀ {k : Type} [Field k] (v : Place k) {p : ℕ},v.Gauss p x →
      n < p → z ≠ 0 → v.A.valuation z = 1 := by
  obtain ⟨f,hf,he⟩ := hx.isAlgebraic.1 z
  rw [aeval_eq_sum_range] at he
  simp only [Algebra.smul_def] at he
  let s := range (f.natDegree+1)
  choose n hn using fun j => coefficient_limit hx (f.coeff j)
  refine ⟨s.sup n,?_⟩
  intro k _ v p hg h hz
  have ht : ∃ i ∈ s,(f.coeff i : ℂ) * z^i ≠ 0 := by
    refine ⟨f.natDegree,mem_range.mpr (Nat.lt_succ_self _),mul_ne_zero ?_ (pow_ne_zero _ hz)⟩
    exact fun e => hf (leadingCoeff_eq_zero.mp (Subtype.ext e))
  obtain ⟨i,hi,j,hj,hne,ei,ej,et⟩ := v.tie _ _ he ht
  have h₁ := hn i v hg (lt_of_le_of_lt (le_sup (f := n) hi) h) (left_ne_zero_of_mul ei)
  have h₂ := hn j v hg (lt_of_le_of_lt (le_sup (f := n) hj) h) (left_ne_zero_of_mul ej)
  rcases hne.lt_or_gt with e|e
  · exact unit_tie hz h₁ h₂ e et
  exact unit_tie hz h₂ h₁ e et.symm

theorem finite_limit (hx : IsTranscendenceBasis ℤ x) {S : Set ℂ} (hs : S.Finite) :
    ∃ n : ℕ,∀ {k : Type} [Field k] (v : Place k) {p : ℕ},v.Gauss p x →
      n < p → v.Avoids S := by
  choose n hn using scalar_limit hx
  refine ⟨hs.toFinset.sup n,?_⟩
  intro k _ v p hg h z hz hz'
  exact hn z v hg (lt_of_le_of_lt (le_sup (f := n) (hs.mem_toFinset.mpr hz)) h) hz'

end Holant.Descent.Place
