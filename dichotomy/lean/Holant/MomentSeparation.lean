import Holant.MomentConcentration
import Mathlib.Tactic.FunProp

/-! Moment separation from a local tangency estimate. The first overlap
may attain its maximum on a whole stabilizer. The second overlap stays a
fixed distance below that maximum in real part. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Moments

open Filter Topology MeasureTheory

variable {G I : Type} {E : ℝ} {x f y k : G → ℂ}

def Tangent (E : ℝ) (x f : G → ℂ) (u : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ g, E - (x g).re < δ → |(x g).im| ≤ ε * (E - (x g).re) ∧ ‖f g - u‖ ≤ ε

private theorem sector (u : ℂ) (hu : 0 < u.re) (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ∀ r : ℝ, ‖z - u‖ ≤ ε → |r| ≤ ε →
      u.re / 2 ≤ (z / (1 - r * Complex.I)^L).re := by
  let H (p : ℂ × ℝ) := (p.1 / (1 - (p.2 : ℂ) * Complex.I)^L).re
  have hc : ContinuousAt H (u,0) := by
    unfold H
    fun_prop (disch := simp)
  have hh : H (u,0) = u.re := by simp [H]
  have hf : ∀ᶠ p in 𝓝 (u, (0 : ℝ)), u.re / 2 < H p :=
    hc.eventually (lt_mem_nhds (by rw [hh]; linarith))
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp hf
  refine ⟨d/2, by linarith, fun z r hz hr => (he (y := (z,r)) ?_).le⟩
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,Real.dist_eq,sub_zero]
  exact ⟨hz.trans_lt (by linarith),hr.trans_lt (by linarith)⟩

private theorem normalize (m : ℕ) (E t : ℝ) (w z : ℂ) (ht : 0 < t + (E-w.re)) :
    (z / (((E+t : ℝ) : ℂ) - w)^m).re =
    (z / (1 - ((w.im / (t + (E-w.re)) : ℝ) : ℂ) * Complex.I)^m).re /
      (t + (E-w.re))^m := by
  let d := t + (E-w.re)
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have he : ((E+t : ℝ) : ℂ) - w =
      (1 - ((w.im / d : ℝ) : ℂ) * Complex.I) * (d : ℂ) := by
    rw [Complex.ofReal_div,sub_mul,one_mul,mul_right_comm, div_mul_cancel₀ _ hd]
    unfold d
    rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_sub]
    conv_lhs => rhs; rw [← Complex.re_add_im w]
    ring
  rw [he,mul_pow,div_mul_eq_div_div, ← Complex.ofReal_pow,Complex.div_ofReal_re]

private theorem lower {u : ℂ} (hu : 0 < u.re) (ha : Tangent E x f u) (hx : ∀ g, ‖x g‖ ≤ E)
    (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∀ g, E - (x g).re < δ →
      (u.re / 2) / (t + (E - (x g).re))^L ≤ (pole (E+t) x f L g).re := by
  obtain ⟨ε,hε,he⟩ := sector u hu L
  obtain ⟨δ,hd,h⟩ := ha ε hε
  refine ⟨δ,hd,fun t ht g hg => ?_⟩
  have hn := sub_nonneg.mpr ((Complex.re_le_norm _).trans (hx g))
  have hp := add_pos_of_pos_of_nonneg ht hn
  obtain ⟨hi,hf⟩ := h g hg
  unfold pole
  rw [normalize L E t _ _ hp]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hp.le L)
  apply he _ _ hf
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht.le) hε.le)

theorem upper {t B d : ℝ} (ht : 0 < t) (hd : 0 < d) (g : G) (hx : d ≤ E - (x g).re)
    (hf : ‖f g‖ ≤ B) (L : ℕ) : ‖pole (E+t) x f L g‖ ≤ B / d^L := by
  have h : d ≤ ‖((E+t : ℝ) : ℂ) - x g‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith
  rw [pole,norm_div,norm_pow]
  exact div_le_div₀ ((norm_nonneg _).trans hf) hf (pow_pos hd L) (pow_le_pow_left₀ hd.le h L)

variable [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Fintype I]

theorem separate {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (A : Grid (fun g => E - (x g).re) I)
    (ax : Continuous x) (ay : Continuous y) (af : Continuous f) (ak : Continuous k)
    (hx : ∀ g, ‖x g‖ ≤ E) (hy : ∀ g, ‖y g‖ ≤ E)
    {u : ℂ} (hu : 0 < u.re) (ha : Tangent E x f u)
    {d : ℝ} (hd : 0 < d) (hgap : ∀ g, d ≤ E - (y g).re) :
    ∃ n, moment μ x f n ≠ moment μ y k n := by
  let L := Fintype.card I + 1
  obtain ⟨δ,hδ,hlo⟩ := lower hu ha hx L
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn af.continuousOn
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ak.continuousOn
  have hp : 0 ≤ B := (norm_nonneg _).trans (hB 1 (Set.mem_univ _))
  let F (t : ℝ) (g : G) := pole (E+t) x f L g - pole (E+t) y k L g
  have hc (t : ℝ) (ht : 0 < t) : Continuous (F t) :=
    (pole_continuous ax af hx (lt_add_of_pos_right E ht) L).sub
      (pole_continuous ay ak hy (lt_add_of_pos_right E ht) L)
  have h₁ (t : ℝ) (ht : 0 < t) (g : G) : (pole (E+t) y k L g).re ≤ C / d^L :=
    (Complex.re_le_norm _).trans (upper ht hd g (hgap g) (hC g (Set.mem_univ _)) L)
  let b := B / δ^L + C / d^L
  have h₂ (t : ℝ) (ht : 0 < t) (g : G) : 0 ≤ (F t g).re + b := by
    unfold F b
    rw [Complex.sub_re]
    have hj := h₁ t ht g
    by_cases h : E - (x g).re < δ
    · have hn := sub_nonneg.mpr ((Complex.re_le_norm _).trans (hx g))
      have hl := hlo t ht g h
      have hv : 0 ≤ (pole (E+t) x f L g).re := le_trans (by positivity) hl
      linarith [show 0 ≤ B / δ^L by positivity]
    have z := upper (f := f) ht hδ g (le_of_not_gt h) (hB g (Set.mem_univ _)) L
    have ht' := (Complex.abs_re_le_norm _).trans z
    linarith [(abs_le.mp ht').1]
  have h₃ (t : ℝ) (ht : 0 < t) (hd' : t < δ) (g : G) (hg : E - (x g).re ≤ t) :
      (u.re / 2) / (2*t)^L ≤ (F t g).re + b := by
    have hn := sub_nonneg.mpr ((Complex.re_le_norm _).trans (hx g))
    have ls : (u.re / 2) / (2*t)^L ≤ (pole (E+t) x f L g).re :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) L)
        (pow_le_pow_left₀ (by positivity) (by linarith) L)) (hlo t ht g (hg.trans_lt hd'))
    unfold F b
    rw [Complex.sub_re]
    linarith [h₁ t ht g,show 0 ≤ B / δ^L by positivity]
  obtain ⟨t,ht,hne⟩ := peak (μ := μ) (a := u.re / 2) A F hc (by positivity) hδ h₂ h₃
  by_contra! he
  exact hne (resolvent_eq ax ay af ak hx hy ((norm_nonneg _).trans (hx 1))
    (lt_add_of_pos_right E ht) he L)

end Holant.Moments
