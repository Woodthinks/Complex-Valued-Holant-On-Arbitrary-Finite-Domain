import Holant.ChannelFlagOverlap
import Holant.ChannelFlagVelocity

/-!
# A balanced limit after a physical change of labels

The first-order equations for the row and column paths differ by a
strict spectral comparison. Equality forces the two densities to agree.
This also transports all physical tests to the new balanced tensor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)

theorem spectral_eq (V W : Rot D) (p q : D → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (h : ∀ r, (trace ((realRotate V (price r ∘ p) - realRotate W (price r ∘ q)) *
      (realRotate V p - realRotate W q))).re = 0) :
    realRotate V p = realRotate W q := by
  obtain ⟨r,hpr,hqr⟩ := lower_price p q
  specialize h r
  let X := realRotate V (price r ∘ p) - realRotate W (price r ∘ q)
  let Y := realRotate V p - realRotate W q
  have hy : Xᴴ = X := ((realRotate_hermitian _ _).sub (realRotate_hermitian _ _)).eq
  have he : (pair (turn V W X) (turn V W Y)).re = 0 := by
    rw [turn_pair,pair_eq,hy]
    exact h
  simp only [pair,Complex.re_sum,X,Y,turn_entry,scalar_pair,Function.comp_apply] at he
  let s (i j : D) := (price r (p i) - price r (q j)) * (p i - q j)
  have hn (i j : D) : 0 ≤ s i j * Complex.normSq ((V.valᴴ * W.val) i j) := by
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    by_cases hi : p i = q j
    · simp [s,hi]
    exact (price_pos (hp i) (hq j) (hpr i) (hqr j) hi).le
  apply sub_eq_zero.mp
  apply turn_zero V W
  ext i j
  rw [turn_entry,Matrix.zero_apply]
  by_cases hi : p i = q j
  · simp [hi]
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => hn i j)).mp he i (mem_univ i)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp hx j (mem_univ j)
  have hc : s i j ≠ 0 := (price_pos (hp i) (hq j) (hpr i) (hqr j) hi).ne'
  rw [Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc),mul_zero]

variable [Nonempty D]

open Filter Topology

theorem Minimum.stationary (H : Physical S) (m : Minimum S T U) (a : C) {M : Gauge.M D}
    (hm : M.PosSemidef) (hg : (spot D (a,false)).Allows S M) (hf : Fits U a (powerAt hm 0))
    (r : ℝ) :
    (trace (realRotate hm.isHermitian.eigenvectorUnitary (price r ∘ hm.isHermitian.eigenvalues) *
      (row U a - col U a))).re = 0 := by
  let V := hm.isHermitian.eigenvectorUnitary
  let q := price r ∘ hm.isHermitian.eigenvalues
  let f (t : ℝ) := slot a (tilt V q t) * U * slot a (tilt V q (-t))
  have hx : IsLocalMin (fun t => normSq (f t)) 0 := by
    have he : f 0 = U := by
      simp only [f,neg_zero,tilt_zero,slot_one,Matrix.one_mul,Matrix.mul_one]
    change ∀ᶠ t in 𝓝 (0:ℝ), normSq (f 0) ≤ normSq (f t)
    rw [he]
    exact Filter.Eventually.of_forall (fun t => m.tilt_min H a hm hg hf r t)
  have ht := (mul_eq_zero.mp (hx.hasDerivAt_eq_zero (variation V q U a))).resolve_left two_ne_zero
  rw [stress,pair_eq,mul_sub,trace_sub,← pair_eq,← pair_eq,row_pair,col_pair] at ht
  rw [Matrix.mul_sub,Matrix.trace_sub]
  exact ht

theorem Minimum.balanced (H : Physical S) (m : Minimum S T U) : Balanced U := by
  apply equal_balanced
  intro a
  have hr := row_pos U a
  have hc := col_pos U a
  have er : realRotate hr.isHermitian.eigenvectorUnitary hr.isHermitian.eigenvalues = row U a :=
    hr.isHermitian.spectral_theorem.symm
  have ec : realRotate hc.isHermitian.eigenvectorUnitary hc.isHermitian.eigenvalues = col U a :=
    hc.isHermitian.spectral_theorem.symm
  refine er.symm.trans ((spectral_eq _ _ _ _ hr.eigenvalues_nonneg hc.eigenvalues_nonneg ?_).trans ec)
  intro r
  rw [er,ec,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,
    m.stationary H a hr (m.mem.row H a) (m.rows H a) r,
    m.stationary H a hc (m.mem.col H a) (m.cols H a) r,sub_zero]

theorem Has.balanced (H : Physical S) (h : Has S T) :
    ∃ U ∈ closure (orbit T), Balanced U ∧ Physical (start U) := by
  obtain ⟨U,m⟩ := h.minimum
  exact ⟨U,m.limit,m.balanced H,m.mem.physical H (m.balanced H)⟩

end Holant.Many.Restart