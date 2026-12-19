import Holant.ChannelRankStratum

/-! Stable rank in a convergent family of positive forms gives a common
positive spectral lower bound, including at singular supports. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- A convergent sequence of positive matrices with eventually constant rank
equal to the limiting rank has a uniform lower bound on all positive
eigenvalues, expressed in the matrix order. -/
theorem eventual_square_gap_of_rank {A : ℕ → Op X} {B : Op X}
    (ha : Tendsto A atTop (𝓝 B)) (hp : ∀ n, (A n).PosSemidef)
    (hr : ∀ᶠ n in atTop, (A n).rank = B.rank) :
    ∃ d : ℂ, 0 < d ∧ ∀ᶠ n in atTop, d • A n ≤ A n * A n := by
  by_contra h
  let m (n : ℕ) : ℝ := (1 / 2 : ℝ)^n
  have hm (n : ℕ) : 0 < (m n : ℂ) := Complex.pos_iff.mpr ⟨pow_pos (by norm_num) n,rfl⟩
  have hbad (n : ℕ) : ∃ k ≥ n, ¬ (m n : ℂ) • A k ≤ A k * A k := by
    have hf : ¬ ∀ᶠ k in atTop, (m n : ℂ) • A k ≤ A k * A k := fun he => h ⟨_,hm n,he⟩
    exact frequently_atTop.mp (not_eventually.mp hf) n
  choose ψ hψ hbad using hbad
  have hψlim : Tendsto ψ atTop atTop := tendsto_atTop_mono (fun _ => hψ _) tendsto_id
  obtain ⟨φ,d,hφ,hd,hdg⟩ := positive_diagonal (ha.comp hψlim)
    (fun n => hp (ψ n)) (hψlim.eventually hr)
  have hlim : Tendsto m atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ n in atTop, (m (φ n) : ℂ) ≤ d := by
    have hd' := Complex.pos_iff.mp hd
    filter_upwards [(hlim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hd'.1)] with n hn
    exact Complex.le_def.mpr ⟨hn.le,by simpa only [Complex.ofReal_im] using hd'.2⟩
  have hgood : ∀ᶠ n in atTop, (m (φ n) : ℂ) • A (ψ (φ n)) ≤ A (ψ (φ n)) * A (ψ (φ n)) := by
    filter_upwards [hsmall,hdg] with n hn hg
    obtain ⟨U,p,hU,hp'⟩ := hg
    have he := diagonal_square_gap (hp (ψ (φ n))) hU hp'
    apply le_trans _ he
    apply sub_nonneg.mp
    rw [← sub_smul]
    exact ((hp (ψ (φ n))).smul (sub_nonneg.mpr hn)).nonneg
  obtain ⟨n,hn⟩ := hgood.exists
  exact hbad (φ n) hn

end Holant.Channel
