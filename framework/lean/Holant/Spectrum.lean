import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
# Trace witnesses for two-wire transfers

The algebraic steps in the simultaneous spectral witness and the active summand formula. Eigenvalue labels can be repeated. We
sum over ordered pairs and double the trace difference to avoid divisions.
-/

namespace Holant.Spectrum

open Matrix

variable {ι K : Type*} [Fintype ι]

section Scalar

variable [CommRing K]

/-- Scalar expression for the trace difference evaluated on a list of powers. -/
def gap (x : ι → K) : K :=
  (∑ i, x i) * (∑ i, x i ^ 3) - (∑ i, x i ^ 2) ^ 2

theorem twice_gap (x : ι → K) :
    2 * gap x = ∑ i, ∑ j, x i * x j * (x i - x j) ^ 2 := by
  calc
    2 * gap x =
        (∑ i, x i ^ 3) * (∑ j, x j) + (∑ i, x i) * (∑ j, x j ^ 3)
          - 2 * ((∑ i, x i ^ 2) * (∑ j, x j ^ 2)) := by unfold gap; ring
    _ = _ := by
      simp only [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem gap_zero_of_equal_nonzero [IsDomain K] [CharZero K] (x : ι → K)
    (h : ∀ i j, x i ≠ 0 → x j ≠ 0 → x i = x j) : gap x = 0 := by
  apply (mul_eq_zero.mp (show 2 * gap x = 0 from ?_)).resolve_left (by exact two_ne_zero)
  rw [twice_gap]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : x i = 0
  · simp [hi]
  by_cases hj : x j = 0
  · simp [hj]
  simp [h i j hi hj]

end Scalar

/-- One positive off-diagonal summand forces strict positivity. -/
theorem gap_pos_of_unit_and_interior (x : ι → ℝ) (h : ∀ i, 0 ≤ x i)
    (i j : ι) (hi : x i = 1) (hj : 0 < x j ∧ x j < 1) : 0 < gap x := by
  have nn (a b : ι) : 0 ≤ x a * x b * (x a - x b)^2 :=
    mul_nonneg (mul_nonneg (h _) (h _)) (sq_nonneg _)
  suffices 0 < 2 * gap x from pos_of_mul_pos_right this (by positivity)
  rw [twice_gap]
  refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => nn a b) ⟨i, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun b _ => nn i b) ⟨j, Finset.mem_univ _, ?_⟩
  rw [hi, one_mul]
  exact mul_pos hj.1 (pow_pos (sub_pos.mpr hj.2) _)

theorem channel_gap_pos (x : ι → ℝ) (h : ∀ i, 0 ≤ x i)
    (i j : ι) (hi : x i = 1) (hj : 0 < x j ∧ x j < 1) (k : ℕ) (hk : 0 < k) :
    0 < gap (fun a => x a ^ k) := by
  apply gap_pos_of_unit_and_interior _ (fun a => pow_nonneg (h a) _) i j
  · simp [hi]
  · exact ⟨pow_pos hj.1 _, pow_lt_one₀ hj.1.le hj.2 hk.ne'⟩

section Matrices

variable [DecidableEq ι] [CommRing K]

/-- The polynomial trace witness L_m. -/
def traceGap (A : Matrix ι ι K) (m : ℕ) : K :=
  trace (A^m) * trace (A^(3*m)) - trace (A^(2*m))^2

/-- Power sums with multiplicity, including the zeroth power. -/
def HasTraceSpectrum (A : Matrix ι ι K) (x : ι → K) : Prop :=
  ∀ k : ℕ, trace (A^k) = ∑ i, x i ^ k

theorem traceGap_eq {A : Matrix ι ι K} {x : ι → K} (h : HasTraceSpectrum A x) (m : ℕ) :
    traceGap A m = gap (fun i => x i ^ m) := by
  unfold traceGap gap
  rw [h, h, h, Nat.mul_comm 3 m, Nat.mul_comm 2 m]
  simp only [pow_mul]

theorem traceGap_pow (A : Matrix ι ι K) (l m : ℕ) :
    traceGap (A^l) m = traceGap A (l*m) := by
  unfold traceGap
  simp only [← pow_mul]
  rw [Nat.mul_left_comm l 3 m, Nat.mul_left_comm l 2 m]

theorem traceSpectrum_similar {A : Matrix ι ι K} {x : ι → K} (P : (Matrix ι ι K)ˣ)
    (h : HasTraceSpectrum A x) :
    HasTraceSpectrum ((↑P : Matrix ι ι K) * A * (↑P⁻¹ : Matrix ι ι K)) x := by
  intro k
  rw [P.conj_pow, Matrix.trace_units_conj, h]

theorem traceSpectrum_diagonal (x : ι → K) : HasTraceSpectrum (Matrix.diagonal x) x := by
  intro k
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

/-- Upper triangular representatives include Jordan blocks of any size. -/
theorem traceSpectrum_triangular [LinearOrder ι] {A : Matrix ι ι K} (hA : A.BlockTriangular id) :
    HasTraceSpectrum A (fun i => A i i) := by
  have diagpow (k : ℕ) (i : ι) : (A^k) i i = A i i ^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih, pow_succ]
      · intro j _ hij
        rcases lt_or_gt_of_ne hij with hj | hj
        · rw [(hA.pow k) (show id j < id i from hj), zero_mul]
        · rw [hA (show id i < id j from hj), mul_zero]
      · simp
  intro k
  simp only [Matrix.trace, Matrix.diag_apply, diagpow]

theorem traceGap_zero [IsDomain K] [CharZero K] {A : Matrix ι ι K} {x : ι → K}
    (h : HasTraceSpectrum A x) (m : ℕ) (hm : 0 < m)
    (hp : ∀ i j, x i ≠ 0 → x j ≠ 0 → x i ^ m = x j ^ m) : traceGap A m = 0 := by
  rw [traceGap_eq h]
  refine gap_zero_of_equal_nonzero _ ?_
  intro i j hi hj
  apply hp i j
  · intro he
    exact hi (by simp [he, hm.ne'])
  · intro he
    exact hj (by simp [he, hm.ne'])

end Matrices

/-- If the witness survives, some nonzero ratio escapes the prescribed exponent. -/
theorem exists_ratio_ne_one [DecidableEq ι] {A : Matrix ι ι ℂ} {x : ι → ℂ}
    (h : HasTraceSpectrum A x) (m : ℕ) (hm : 0 < m) (hgap : traceGap A m ≠ 0) :
    ∃ i j, x i ≠ 0 ∧ x j ≠ 0 ∧ (x i / x j) ^ m ≠ 1 := by
  by_contra! hn
  apply hgap
  apply traceGap_zero h m hm
  intro i j hi hj
  have he := hn i j hi hj
  rw [div_pow] at he
  exact (div_eq_one_iff_eq (pow_ne_zero m hj)).mp he

/-- A bound on finite orders fixes a single trace test. Its nonvanishing
certifies a non-torsion ratio. The order bound is an arithmetic input. -/
theorem exists_nontorsion_ratio [DecidableEq ι] {A : Matrix ι ι ℂ} {x : ι → ℂ}
    (h : HasTraceSpectrum A x) (bound : ℕ)
    (hb : ∀ i j, x i ≠ 0 → x j ≠ 0 →
      (∃ n : ℕ, 0 < n ∧ (x i / x j) ^ n = 1) →
      ∃ n : ℕ, 0 < n ∧ n ≤ bound ∧ (x i / x j) ^ n = 1)
    (hgap : traceGap A bound.factorial ≠ 0) :
    ∃ i j, x i ≠ 0 ∧ x j ≠ 0 ∧ ∀ n : ℕ, 0 < n → (x i / x j) ^ n ≠ 1 := by
  obtain ⟨i, j, hi, hj, he⟩ := exists_ratio_ne_one h _ (Nat.factorial_pos bound) hgap
  refine ⟨i, j, hi, hj, ?_⟩
  intro n hn heq
  obtain ⟨k, hk, hle, hp⟩ := hb i j hi hj ⟨n, hn, heq⟩
  obtain ⟨l, hl⟩ := Nat.dvd_factorial hk hle
  apply he
  rw [hl, pow_mul, hp, one_pow]

theorem ofReal_gap (x : ι → ℝ) : gap (fun i => (x i : ℂ)) = ((gap x : ℝ) : ℂ) := by
  change gap (fun i => Complex.ofRealHom (x i)) = Complex.ofRealHom (gap x)
  simp only [gap, map_mul, map_sum, map_pow, map_sub]

theorem traceGap_channel_ne_zero [DecidableEq ι] {S : Matrix ι ι ℂ} (x : ι → ℝ)
    (hs : HasTraceSpectrum S (fun i => (x i : ℂ))) (h : ∀ i, 0 ≤ x i)
    (i j : ι) (hi : x i = 1) (hj : 0 < x j ∧ x j < 1)
    (l m : ℕ) (hl : 0 < l) (hm : 0 < m) : traceGap (S^l) m ≠ 0 := by
  rw [traceGap_pow, traceGap_eq hs]
  have hx := channel_gap_pos x h i j hi hj (l*m) (Nat.mul_pos hl hm)
  have hp : gap (fun a => (x a : ℂ)^(l*m)) = ((gap (fun a => x a ^ (l*m)) : ℝ) : ℂ) := by
    rw [← ofReal_gap]
    simp only [Complex.ofReal_pow]
  rw [hp]
  intro he
  apply hx.ne'
  apply Complex.ofReal_injective
  simpa using he

section Multiplicity

open scoped Classical

universe u
variable {α β : Type u} [Fintype α] [Fintype β] (x : α → ℂ) (y : β → ℂ)

private theorem sum_prod_eq (h : ∀ k : ℕ, 0 < k → ∑ i, x i ^ k = ∑ i, y i ^ k)
    (s : Finset ℂ) (k : ℕ) (hk : 0 < k) :
    (∑ i, x i ^ k * ∏ b ∈ s, (x i - b)) = ∑ i, y i ^ k * ∏ b ∈ s, (y i - b) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using h k hk
  | @insert a s ha ih =>
    have aux (z : ℂ) : z ^ k * ∏ b ∈ insert a s, (z - b) =
        z ^ (k+1) * ∏ b ∈ s, (z - b) - a * (z ^ k * ∏ b ∈ s, (z - b)) := by
      rw [Finset.prod_insert ha, pow_succ]
      ring
    simp only [aux, Finset.sum_sub_distrib, ← Finset.mul_sum, ih (k+1) (Nat.succ_pos k), ih k hk]

/-- Positive power sums recover every nonzero multiplicity, even across
different dimensions. The interpolating polynomial vanishes at zero. -/
theorem nonzero_multiplicity_eq
    (h : ∀ k : ℕ, 0 < k → ∑ i, x i ^ k = ∑ i, y i ^ k) (a : ℂ) (ha : a ≠ 0) :
    (Finset.univ.filter fun i => x i = a).card = (Finset.univ.filter fun i => y i = a).card := by
  let s := (Finset.univ.image x ∪ Finset.univ.image y).erase a
  let f := fun z : ℂ => z * ∏ b ∈ s, (z - b)
  have hfa : f a ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun b hb =>
    sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)
  have aux {γ : Type u} [Fintype γ] (z : γ → ℂ) (hz : ∀ i, z i ≠ a → z i ∈ s) :
      ∑ i, f (z i) = ((Finset.univ.filter fun i => z i = a).card : ℂ) * f a := by
    calc
      _ = ∑ i, if z i = a then f a else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : z i = a
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          unfold f
          rw [Finset.prod_eq_zero (hz i hi) (sub_self _), mul_zero]
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have eq : ∑ i, f (x i) = ∑ i, f (y i) := by
    simpa only [f, pow_one] using sum_prod_eq x y h s 1 Nat.one_pos
  rw [aux x (fun i hi => Finset.mem_erase.mpr ⟨hi, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩),
    aux y (fun i hi => Finset.mem_erase.mpr ⟨hi, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)] at eq
  exact_mod_cast (mul_right_cancel₀ hfa eq)

/-- Equality of cycle traces at positive multiples of p determines the
nonzero multiplicities after taking p-th powers. -/
theorem progression_multiplicity_eq [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hx : HasTraceSpectrum A x)
    (hy : HasTraceSpectrum B y) (p : ℕ)
    (h : ∀ k : ℕ, 0 < k → trace (A ^ (p * k)) = trace (B ^ (p * k)))
    (a : ℂ) (ha : a ≠ 0) :
    (Finset.univ.filter fun i => x i ^ p = a).card =
      (Finset.univ.filter fun i => y i ^ p = a).card := by
  refine nonzero_multiplicity_eq (fun i => x i ^ p) (fun i => y i ^ p) ?_ a ha
  intro k hk
  have he := h k hk
  rw [hx, hy] at he
  simpa only [pow_mul] using he

/-- Spectral multiplicity formula for a transfer and any list of summand
eigenvalues. Repeated summands enter y by repeated indices. -/
theorem trace_multiplicity_eq [DecidableEq α] {A : Matrix α α ℂ}
    (hx : HasTraceSpectrum A x)
    (h : ∀ k : ℕ, 0 < k → trace (A ^ k) = ∑ i, y i ^ k) (a : ℂ) (ha : a ≠ 0) :
    (Finset.univ.filter fun i => x i = a).card = (Finset.univ.filter fun i => y i = a).card := by
  refine nonzero_multiplicity_eq x y ?_ a ha
  intro k hk
  rw [← hx, h k hk]

end Multiplicity


section GeneralSpectrum

open Polynomial

variable [DecidableEq ι]

/-- Normalize one eigenvector at a nonzero coordinate i. A rank-one shear
then sends e_i to the normalized vector and has an explicit inverse. -/
private theorem shear [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∃ (P : (Matrix ι ι ℂ)ˣ) (i : ι), ∀ j, j ≠ i →
      ((↑P⁻¹ : Matrix ι ι ℂ) * A * (↑P : Matrix ι ι ℂ)) j i = 0 := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
  change v i ≠ 0 at hi
  let u : ι → ℂ := (v i)⁻¹ • v
  have hui : u i = 1 := by simp [u, hi]
  have hAu : A *ᵥ u = a • u := by
    have hv' : A *ᵥ v = a • v := hv.apply_eq_smul
    unfold u
    rw [mulVec_smul, hv', smul_comm]
  let e : ι → ℂ := Pi.single i 1
  let N := vecMulVec (u - e) e
  have hN : N * N = 0 := by
    unfold N
    rw [vecMulVec_mul_vecMulVec]
    have he : e ⬝ᵥ (u - e) = 0 := by simp [e, single_dotProduct, hui]
    rw [he, zero_smul]
    ext r c
    simp
  let P : (Matrix ι ι ℂ)ˣ := ⟨1 + N, 1 - N, by
    rw [mul_sub, mul_one, add_mul, one_mul, hN, add_zero, add_sub_cancel_right], by
    rw [sub_mul, one_mul, mul_add, mul_one, hN, add_zero, add_sub_cancel_right]⟩
  have hP : (↑P : Matrix ι ι ℂ) *ᵥ e = u := by
    change (1 + N) *ᵥ e = u
    rw [add_mulVec, one_mulVec, show N = vecMulVec (u - e) e from rfl, vecMulVec_mulVec]
    have he : e ⬝ᵥ e = 1 := by simp [e]
    rw [he, MulOpposite.op_one, one_smul, add_sub_cancel]
  have hQ : (↑P⁻¹ : Matrix ι ι ℂ) *ᵥ u = e := by
    rw [← hP, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hcol : ((↑P⁻¹ : Matrix ι ι ℂ) * A * (↑P : Matrix ι ι ℂ)) *ᵥ e = a • e := by
    rw [← mulVec_mulVec, hP, ← mulVec_mulVec, hAu, mulVec_smul, hQ]
  rw [show e = Pi.single i (1 : ℂ) from rfl, mulVec_single_one] at hcol
  refine ⟨P, i, ?_⟩
  intro j hj
  simpa [hj] using congrFun hcol j

private abbrev rest (i : ι) := {j : ι // j ≠ i}

private def corner (A : Matrix ι ι ℂ) (i : ι) : Matrix (rest i) (rest i) ℂ :=
  A.submatrix Subtype.val Subtype.val

private theorem split_trace (A : Matrix ι ι ℂ) (i : ι) (hi : ∀ j, j ≠ i → A j i = 0)
    (k : ℕ) : trace (A ^ k) = A i i ^ k + trace (corner A i ^ k) := by
  have col (l : ℕ) (j : ι) (hj : j ≠ i) : (A ^ l) j i = 0 := by
    induction l with
    | zero => simp [hj]
    | succ l ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : b = i
      · simp [hb, ih]
      · simp [hi b hb]
  have diag (l : ℕ) : (A ^ l) i i = A i i ^ l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih, pow_succ]
      · exact fun b _ hb => by rw [hi b hb, mul_zero]
      · simp
  have lower (l : ℕ) (a b : rest i) : (A ^ l) a.1 b.1 = (corner A i ^ l) a b := by
    induction l generalizing b with
    | zero => simp [Matrix.one_apply, Subtype.ext_iff]
    | succ l ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_eq_add_sum_subtype_ne _ i, col l a a.property, zero_mul, zero_add]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [ih j]
      rfl
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, diag]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => lower k j j)

private theorem split_charpoly (A : Matrix ι ι ℂ) (i : ι) (hi : ∀ j, j ≠ i → A j i = 0) :
    A.charpoly = (X - C (A i i)) * (corner A i).charpoly := by
  let e : Unit ⊕ rest i ≃ ι := {
    toFun := Sum.elim (fun _ => i) Subtype.val
    invFun := fun j => if h : j = i then Sum.inl () else Sum.inr ⟨j, h⟩
    left_inv := by
      rintro (⟨⟩ | j)
      · simp
      · simp [j.property]
    right_inv := by
      intro j
      by_cases h : j = i <;> simp [h]
  }
  let R : Matrix Unit (rest i) ℂ := Matrix.of fun _ j => A i j.val
  have hb : Matrix.reindex e.symm e.symm A =
      Matrix.fromBlocks (Matrix.diagonal (fun _ : Unit => A i i)) R 0 (corner A i) := by
    ext (⟨⟩ | a) (⟨⟩ | b)
    · simp [Matrix.reindex_apply, e]
    · rfl
    · exact hi a a.property
    · rfl
  rw [← Matrix.charpoly_reindex e.symm A, hb, Matrix.charpoly_fromBlocks_zero₂₁,
    Matrix.charpoly_diagonal, Fintype.prod_unique]

universe u

private theorem spectrum_induction (n : ℕ) :
    ∀ (J : Type u) [Fintype J] [DecidableEq J], Fintype.card J = n →
      ∀ A : Matrix J J ℂ, ∃ x : J → ℂ,
        HasTraceSpectrum A x ∧ A.charpoly = ∏ j, (X - C (x j)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ _ hn A
    cases isEmpty_or_nonempty J with
    | inl h =>
      refine ⟨0, ?_, ?_⟩
      · intro k
        simp [Matrix.trace]
      · simp
    | inr h =>
      obtain ⟨P, i, hi⟩ := shear A
      let B := (↑P⁻¹ : Matrix J J ℂ) * A * (↑P : Matrix J J ℂ)
      have hlt : Fintype.card (rest i) < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      obtain ⟨x, hx, hp⟩ := ih _ hlt (rest i) rfl (corner B i)
      let y : J → ℂ := fun j => if hj : j = i then B i i else x ⟨j, hj⟩
      have heq (j : rest i) : y j.val = x j := by simp [y, j.property]
      have hy : y i = B i i := by simp [y]
      refine ⟨y, ?_, ?_⟩
      · intro k
        have hb : trace (B ^ k) = trace (A ^ k) := by
          unfold B
          have hc := P⁻¹.conj_pow A k
          rw [inv_inv] at hc
          rw [hc, Matrix.trace_units_conj']
        rw [← hb, split_trace B i hi, hx, Fintype.sum_eq_add_sum_subtype_ne (fun j => y j ^ k) i, hy]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by rw [heq j])
      · have hb : B.charpoly = A.charpoly := by
          unfold B
          rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj']
        rw [← hb, split_charpoly B i hi, hp, Fintype.prod_eq_mul_prod_subtype_ne
          (fun j => X - C (y j)) i, hy]
        exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => by rw [heq j])

/-- Power sums and characteristic roots with multiplicity for every complex
matrix, including non-diagonalizable ones. -/
theorem exists_traceSpectrum (A : Matrix ι ι ℂ) :
    ∃ x : ι → ℂ, HasTraceSpectrum A x ∧ A.charpoly.roots = Finset.univ.val.map x := by
  obtain ⟨x, hx, he⟩ := spectrum_induction _ ι rfl A
  refine ⟨x, hx, ?_⟩
  rw [he]
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map x)

theorem trace_pow_eq_sum_roots (A : Matrix ι ι ℂ) (k : ℕ) :
    trace (A ^ k) = (A.charpoly.roots.map fun z => z ^ k).sum := by
  obtain ⟨x, hx, hroots⟩ := exists_traceSpectrum A
  rw [hx, hroots, Multiset.map_map]
  rfl

theorem exists_root_ratio_ne_one (A : Matrix ι ι ℂ) (m : ℕ)
    (hm : 0 < m) (hgap : traceGap A m ≠ 0) :
    ∃ a ∈ A.charpoly.roots, ∃ b ∈ A.charpoly.roots,
      a ≠ 0 ∧ b ≠ 0 ∧ (a / b) ^ m ≠ 1 := by
  obtain ⟨x, hx, hroots⟩ := exists_traceSpectrum A
  obtain ⟨i, j, hi, hj, hr⟩ := exists_ratio_ne_one hx m hm hgap
  have mem (l : ι) : x l ∈ A.charpoly.roots := by
    rw [hroots, Multiset.mem_map]
    exact ⟨l, Finset.mem_univ _, rfl⟩
  exact ⟨x i, mem i, x j, mem j, hi, hj, hr⟩

/-- An explicit common exponent for the nonzero spectral ratios forces
vanishing, with no semisimplicity requirement. -/
theorem traceGap_zero_of_ratio_order (A : Matrix ι ι ℂ) (m : ℕ) (hm : 0 < m)
    (ht : ∀ a ∈ A.charpoly.roots, ∀ b ∈ A.charpoly.roots,
      a ≠ 0 → b ≠ 0 → (a / b) ^ m = 1) : traceGap A m = 0 := by
  by_contra h
  obtain ⟨a, ha, b, hb, hna, hnb, hn⟩ := exists_root_ratio_ne_one A m hm h
  exact hn (ht a ha b hb hna hnb)

/-- A torsion order bound leaves just one polynomial test to produce
a non-torsion pair of characteristic roots. -/
theorem exists_nontorsion_root_ratio (A : Matrix ι ι ℂ) (bound : ℕ)
    (hb : ∀ a ∈ A.charpoly.roots, ∀ b ∈ A.charpoly.roots, a ≠ 0 → b ≠ 0 →
      (∃ n : ℕ, 0 < n ∧ (a / b) ^ n = 1) →
      ∃ n : ℕ, 0 < n ∧ n ≤ bound ∧ (a / b) ^ n = 1)
    (hgap : traceGap A bound.factorial ≠ 0) :
    ∃ a ∈ A.charpoly.roots, ∃ b ∈ A.charpoly.roots,
      a ≠ 0 ∧ b ≠ 0 ∧ ∀ n : ℕ, 0 < n → (a / b) ^ n ≠ 1 := by
  obtain ⟨x, hx, hroots⟩ := exists_traceSpectrum A
  have mem (l : ι) : x l ∈ A.charpoly.roots := by
    rw [hroots, Multiset.mem_map]
    exact ⟨l, Finset.mem_univ _, rfl⟩
  obtain ⟨i, j, hi, hj, hr⟩ := exists_nontorsion_ratio hx bound
    (fun i j => hb _ (mem i) _ (mem j)) hgap
  exact ⟨x i, mem i, x j, mem j, hi, hj, hr⟩

/-- Positive cycle traces determine every nonzero algebraic multiplicity
of a transfer, independently of the ambient dimension. -/
theorem rootMultiplicity_eq_of_trace {α β : Type u}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (h : ∀ k : ℕ, 0 < k → trace (A ^ k) = trace (B ^ k)) (a : ℂ) (ha : a ≠ 0) :
    rootMultiplicity a A.charpoly = rootMultiplicity a B.charpoly := by
  classical
  obtain ⟨x, hx, hA⟩ := exists_traceSpectrum A
  obtain ⟨y, hy, hB⟩ := exists_traceSpectrum B
  have hxy := trace_multiplicity_eq x y hx (fun k hk => (h k hk).trans (hy k)) a ha
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, hA, hB]
  simpa only [Multiset.count_map, ← Finset.filter_val, eq_comm (a := a),
    Finset.card] using hxy

end GeneralSpectrum

end Holant.Spectrum
