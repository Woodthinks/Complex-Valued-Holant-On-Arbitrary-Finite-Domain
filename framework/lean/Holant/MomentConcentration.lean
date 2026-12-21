import Holant.MomentGrid
import Holant.MomentKernel

/-! A pole of order above the real coordinate count detects a nonzero
averaged moment. A direct finite covering estimate suffices. No asymptotic
expansion of the Haar density is needed. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Moments
open MeasureTheory
variable {G I : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

theorem positive_translate {J : Type} [Fintype J] (t : J → G) (f : G → ℂ)
    (hf : Continuous f) (h : ∀ g, 0 < ∑ j, (f ((t j)⁻¹ * g)).re) :
    (∫ g, f g ∂μ) ≠ 0 := by
  intro eq
  let b (j : J) (g : G) : ℝ := (f ((t j)⁻¹ * g)).re
  have hb (j : J) : Continuous (b j) := Complex.continuous_re.comp (hf.comp (continuous_const.mul continuous_id))
  have hc : Continuous (fun g => ∑ j, b j g) := continuous_finsetSum _ (fun j _ => hb j)
  have hp := integral_pos_of_integrable_nonneg_nonzero hc (integ (μ := μ) hc)
    (fun g => (h g).le) (h 1).ne'
  have he (j : J) : ∫ g, b j g ∂μ = 0 := by
    unfold b
    rw [integral_mul_left_eq_self (fun g => (f g).re)]
    exact (integral_re (integ (μ := μ) hf)).trans (by rw [eq]; rfl)
  rw [integral_finsetSum _ (fun j _ => integ (hb j))] at hp
  simp [he] at hp

private theorem large_order (k : ℕ) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ b / n < c ∧
      d * (n : ℝ)^k < a / (2 * (b / n))^(k+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (max (b/c) (d * (2*b)^(k+1)/a)))
  have np := (le_max_left _ _).trans_lt hn
  have np' : 0 < n := by exact_mod_cast np
  have ht := (le_max_right _ _).trans_lt hn
  have ht₁ := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt ht)
  have ht₂ := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt ht)
  refine ⟨n,np',(div_lt_iff₀ np).mpr (by rwa [mul_comm]), ?_⟩
  rw [← mul_div_assoc,div_pow,div_div_eq_mul_div,lt_div_iff₀ (by positivity)]
  calc
    _ = (d * (2*b)^(k+1)) * (n : ℝ)^k := by ring
    _ < ((n : ℝ) * a) * (n : ℝ)^k := mul_lt_mul_of_pos_right ht₂ (by positivity)
    _ = _ := by ring

variable [Fintype I]

/-- For arbitrarily small positive t a continuous family has zero integral
only if it fails one of the local growth estimates. -/
theorem peak {q : G → ℝ} (A : Grid q I) (F : ℝ → G → ℂ)
    (hc : ∀ t, 0 < t → Continuous (F t))
    {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hb : ∀ t, 0 < t → ∀ g, 0 ≤ (F t g).re + b)
    (hl : ∀ t, 0 < t → t < δ → ∀ g, q g ≤ t →
      a / (2*t)^(Fintype.card I+1) ≤ (F t g).re + b) :
    ∃ t, 0 < t ∧ (∫ g, F t g ∂μ) ≠ 0 := by
  classical
  let k := Fintype.card I
  let M : ℝ := (k : ℝ) + 1
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨n,hn,hd,he⟩ := large_order k (d := A.side^k * b) ha hm hδ
  let t : ℝ := M / n
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨s,hs⟩ := A.centers hn
  refine ⟨t,ht,positive_translate s _ (hc t ht) ?_⟩
  intro g
  obtain ⟨j,hj⟩ := hs g
  have h₁ := hl t ht hd _ hj
  have h₂ := Finset.single_le_sum (f := fun i => (F t ((s i)⁻¹ * g)).re + b)
    (fun i _ => hb t ht _) (Finset.mem_univ j)
  have h₃ := he.trans_le (h₁.trans h₂)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,mul_pow] at h₃
  rw [mul_right_comm,add_comm] at h₃
  exact pos_of_lt_add_right h₃

end Holant.Moments
