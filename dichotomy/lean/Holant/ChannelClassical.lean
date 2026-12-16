import Holant.ChannelPieces

/-!
# A nonnegative obstruction on the classical labels

The weight on (i,j) is the squared Hilbert--Schmidt norm of the restriction
of a channel power to that pair of central summands. This choice uses only
two copies of a transfer, the second conjugated. The limit loses every
off-diagonal entry, while any one-step nonzero corner survives every power.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Filter Topology

/-- An overlapping pair of rows with a nonsingular principal minor. -/
def ClassicalObstruction {I : Type} (W : Matrix I I ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ ∃ i j, i ≠ j ∧
    0 < W i i ∧ 0 < W i j ∧ 0 < W j j ∧ W i j * W j i < W i i * W j j

/-- The stronger form useful for interpolation on the ratios of pair weights. -/
def StrictClassical {I : Type} (W : Matrix I I ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i j, W i j = W j i) ∧ (∀ i, 0 < W i i) ∧
    (∀ i j, i ≠ j → W i j ^ 2 < W i i * W j j) ∧ ∃ i j, i ≠ j ∧ 0 < W i j

variable [DecidableEq X]

def score (P Q : Op X) (T : Op X →ₗ[ℂ] Op X) : ℝ :=
  ∑ u : X × X, ∑ v : X × X, Complex.normSq
    ((P * T (Matrix.single u.1 u.2 1) * Q) v.1 v.2)

/-- Direct contraction formula with an ordinary conjugate copy. -/
theorem score_contraction (P Q : Op X) (T : Op X →ₗ[ℂ] Op X) :
    (score P Q T : ℂ) = ∑ u : X × X, ∑ v : X × X,
      (P * T (Matrix.single u.1 u.2 1) * Q) v.1 v.2 *
        star ((P * T (Matrix.single u.1 u.2 1) * Q) v.1 v.2) := by
  simp only [score, Complex.ofReal_sum, Complex.star_def,Complex.mul_conj]

theorem score_nonneg (P Q : Op X) (T : Op X →ₗ[ℂ] Op X) : 0 ≤ score P Q T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem score_eq_zero (P Q : Op X) (T : Op X →ₗ[ℂ] Op X) :
    score P Q T = 0 ↔ ∀ B, P * T B * Q = 0 := by
  constructor
  · intro hs B
    have hz (i j : X) : P * T (Matrix.single i j 1) * Q = 0 := by
      ext x y
      have hu := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp
          hs (i,j) (Finset.mem_univ _)
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Complex.normSq_nonneg _)).mp hu (x,y) (Finset.mem_univ _))
    rw [Matrix.matrix_eq_sum_single B]
    simp only [map_sum,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have he : Matrix.single i j (B i j) = B i j • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he,map_smul,Matrix.mul_smul,Matrix.smul_mul,hz,smul_zero]
  · intro hz
    simp [score,hz]

theorem score_pos {P Q : Op X} {T : Op X →ₗ[ℂ] Op X} {B : Op X} (h : P * T B * Q ≠ 0) :
    0 < score P Q T := lt_of_le_of_ne (score_nonneg _ _ _) fun he =>
  h ((score_eq_zero _ _ _).mp he.symm B)

theorem score_swap {P Q : Op X} {T : Op X →ₗ[ℂ] Op X}
    (hp : Pᴴ = P) (hq : Qᴴ = Q) (ht : ∀ B, T Bᴴ = (T B)ᴴ) :
    score P Q T = score Q P T := by
  unfold score
  refine Fintype.sum_equiv (Equiv.prodComm X X) _ _ fun ⟨a,b⟩ =>
    Fintype.sum_equiv (Equiv.prodComm X X) _ _ fun ⟨i,j⟩ => ?_
  have he : Q * T (Matrix.single b a 1) * P = (P * T (Matrix.single a b 1) * Q)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp,hq,← ht,
      Matrix.conjTranspose_single,star_one,Matrix.mul_assoc]
  change Complex.normSq ((P * T (Matrix.single a b 1) * Q) i j) =
    Complex.normSq ((Q * T (Matrix.single b a 1) * P) j i)
  rw [he,Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj]

variable [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem score_limit (h : Supported V) (P Q : Op X) :
    Tendsto (fun n : ℕ => score P Q (linear V ^ n)) atTop (𝓝 (score P Q (expectation h))) := by
  unfold score
  apply tendsto_finsetSum
  intro u _
  apply tendsto_finsetSum
  intro v _
  let f : Op X → ℝ := fun B => Complex.normSq ((P * B * Q) v.1 v.2)
  have hc : Continuous f := Complex.continuous_normSq.comp
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem v.1 v.2)
  simp only [linear_power]
  exact (hc.tendsto (expectation h (Matrix.single u.1 u.2 1))).comp (powers_tendsto h _)

namespace Corners.Chart

variable {L : Labels} {h : Supported V} (C : Chart (fixed h) (sigma V) L)

def classicalMatrix (n : ℕ) : Matrix L.Index L.Index ℝ :=
  Matrix.of fun i j => score (C.central i) (C.central j) (linear V ^ n)

theorem classical_symmetric (n : ℕ) (i j : L.Index) :
    C.classicalMatrix n i j = C.classicalMatrix n j i := by
  apply score_swap (C.central_star i) (C.central_star j)
  intro B
  rw [linear_power, linear_power]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact applyK_star _ _

theorem positive_diag (n : ℕ) (i : L.Index) : 0 < C.classicalMatrix n i i := by
  apply score_pos (B := 1)
  rw [linear_power,Function.iterate_fixed (S_one h),Matrix.mul_one,(C.central_projection i).idem]
  exact C.central_ne i

theorem positive_corner (i j : L.Index) (B : Op X)
    (hb : C.central i * S V B * C.central j ≠ 0) (n : ℕ) :
    0 < C.classicalMatrix n i j := by
  apply score_pos (B := B)
  rw [linear_power,← power_left h (C.central_mem i),← power_right h (C.central_mem j)]
  intro hz
  have he := power_kernel h n hz
  rw [S_mul_right h (show S V (C.central j) = C.central j from C.central_mem j),
    S_mul_left h (show S V (C.central i) = C.central i from C.central_mem i)] at he
  exact hb he

theorem vanishing_corner {i j : L.Index} (hij : i ≠ j) :
    Tendsto (fun n => C.classicalMatrix n i j) atTop (𝓝 0) := by
  have hz := (score_eq_zero (C.central i) (C.central j) (expectation h)).mpr
    (fun B => C.central_cross hij (show expectation h B ∈ fixed h from expectation_fixed h B))
  rw [← hz]
  exact score_limit h _ _

theorem limit_diag (i : L.Index) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun n => C.classicalMatrix n i i) atTop (𝓝 a) := by
  refine ⟨_,?_,score_limit h (C.central i) (C.central i)⟩
  apply score_pos (B := 1)
  rw [expectation_one h,Matrix.mul_one,(C.central_projection i).idem]
  exact C.central_ne i

theorem classical_obstruction (hc : C.Crosses) :
    ∀ᶠ n in atTop, ClassicalObstruction (C.classicalMatrix n) := by
  obtain ⟨i,j,hij,B,hb⟩ := hc
  obtain ⟨a,ha,hta⟩ := C.limit_diag i
  obtain ⟨b,hb',htb⟩ := C.limit_diag j
  have ht := (hta.mul htb).sub ((C.vanishing_corner hij).mul (C.vanishing_corner (Ne.symm hij)))
  have hd : 0 < a * b - 0 * 0 := by simpa using mul_pos ha hb'
  filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
  exact ⟨fun _ _ => score_nonneg _ _ _,i,j,hij,C.positive_diag n i,
    C.positive_corner i j B hb n,C.positive_diag n j,sub_pos.mp hn⟩

theorem strict_classical (hc : C.Crosses) :
    ∀ᶠ n in atTop, StrictClassical (C.classicalMatrix n) := by
  have hpair : ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      C.classicalMatrix n i j ^ 2 < C.classicalMatrix n i i * C.classicalMatrix n j j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    obtain ⟨a,ha,hta⟩ := C.limit_diag i
    obtain ⟨b,hb,htb⟩ := C.limit_diag j
    have ht := (hta.mul htb).sub ((C.vanishing_corner hij).pow 2)
    have hd : 0 < a * b - 0 ^ 2 := by simpa using mul_pos ha hb
    filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
    exact fun _ => sub_pos.mp hn
  obtain ⟨i,j,hij,B,hb⟩ := hc
  filter_upwards [hpair] with n hn
  exact ⟨fun _ _ => score_nonneg _ _ _,C.classical_symmetric n,C.positive_diag n,hn,
    i,j,hij,C.positive_corner i j B hb n⟩

end Corners.Chart
end Holant.Channel