import Holant.Orders
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# A single polynomial trace test on any fixed cut

Equality of all positive power sums fixes the nonzero multiplicities.
Apply this twice to the monomials in the trace difference, then take a
rational linear functional on the divisible hull of the multiplicative
group. The resulting variance vanishes. No choice of an ordering on
algebraic numbers or of a Jordan basis is necessary.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Framework.Spectral
open Spectrum Matrix

abbrev V := DivisibleHull (Additive ℂˣ)

/-- The additive class of a nonzero number, extended by zero at zero. -/
def logClass (x : ℂ) : V :=
  if h : x ≠ 0 then DivisibleHull.mk (Additive.ofMul (Units.mk0 x h)) 1 else 0

theorem torsion_of_equal {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : logClass x = logClass y) : ∃ n : ℕ, 0 < n ∧ (x / y)^n = 1 := by
  simp only [logClass, dite_eq_left hx, dite_eq_left hy] at h
  obtain ⟨u, hu⟩ := DivisibleHull.mk_eq_mk.mp h
  have he : u.val • Additive.ofMul (Units.mk0 x hx) =
      u.val • Additive.ofMul (Units.mk0 y hy) := by simpa using hu
  have hp := congrArg (fun a : Additive ℂˣ => (a.toMul.val : ℂ)) he
  simp only [toMul_nsmul, toMul_ofMul, Units.val_pow_eq_pow_val,
    Units.val_mk0] at hp
  exact ⟨u.val, u.2, by rw [div_pow, hp, div_self (pow_ne_zero _ hy)]⟩

theorem log_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logClass (x*y) = logClass x + logClass y := by
  simp only [logClass, dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy)]
  rw [DivisibleHull.mk_add_mk_left, ← ofMul_mul]
  have hu : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy :=
    Units.ext rfl
  rw [hu]

private theorem coordinate {x : ℂ} (hx : x ≠ 0) (n : ℕ) (φ : Module.Dual ℚ V) :
    φ (logClass (x ^ n)) = n * φ (logClass x) := by
  simp only [logClass, dite_eq_left (pow_ne_zero n hx), dite_eq_left hx]
  have e : Units.mk0 (x^n) (pow_ne_zero n hx) = (Units.mk0 x hx)^n := by
    ext
    simp
  rw [e, ofMul_pow, ← DivisibleHull.nsmul_mk, map_nsmul, nsmul_eq_mul]

section Moments
universe u
variable {ι : Type u} [Fintype ι]

/-- Transfer any statistic vanishing at zero between lists with equal moments. -/
theorem statistics {κ : Type u} [Fintype κ] (x : ι → ℂ) (y : κ → ℂ)
    (h : ∀ k : ℕ, 0 < k → ∑ i, x i ^ k = ∑ i, y i ^ k)
    (f : ℂ → ℚ) (hf : f 0 = 0) : ∑ i, f (x i) = ∑ i, f (y i) := by
  classical
  let s := Finset.univ.image x ∪ Finset.univ.image y
  have count {α : Type u} [Fintype α] (z : α → ℂ) (hz : ∀ i, z i ∈ s) :
      ∑ i, f (z i) = ∑ a ∈ s, ((Finset.univ.filter fun i => z i = a).card : ℚ) * f a := by
    calc
      _ = ∑ i, ∑ a ∈ s, if z i = a then f a else 0 := by
        exact Finset.sum_congr rfl fun i _ => by simp [hz i]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [count x (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      count y (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha, hf]
  · rw [nonzero_multiplicity_eq x y h a ha]

private theorem monomials (z : ι → ℂ)
    (h : ∀ k : ℕ, 0 < k → gap (fun i => z i ^ k) = 0) :
    ∀ k : ℕ, 0 < k →
      ∑ p : ι × ι, (z p.1 * z p.2 ^ 3) ^ k =
      ∑ p : ι × ι, ((z p.1 * z p.2) ^ 2) ^ k := by
  intro k hk
  have a := sub_eq_zero.mp (h k hk)
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul_sum] at a
  simpa only [Fintype.sum_prod_type, mul_pow, ← pow_mul, Nat.mul_comm k] using a

private def delta (φ : Module.Dual ℚ V) (a b : ℂ) : ℚ :=
  φ (logClass (a * b ^ 3)) ^ 2 - φ (logClass ((a * b) ^ 2)) ^ 2

private theorem delta_pair (φ : Module.Dual ℚ V) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    delta φ a b + delta φ b a = 2 * (φ (logClass a) - φ (logClass b))^2 := by
  unfold delta
  rw [log_mul ha (pow_ne_zero 3 hb), log_mul hb (pow_ne_zero 3 ha),
    coordinate (mul_ne_zero ha hb), coordinate (mul_ne_zero hb ha),
    log_mul ha hb, log_mul hb ha, map_add, map_add, map_add, map_add,
    coordinate ha, coordinate hb]
  norm_num
  ring

private theorem no_variance (z : ι → ℂ)
    (h : ∀ k : ℕ, 0 < k → gap (fun i => z i ^ k) = 0)
    (i j : ι) (hi : z i ≠ 0) (hj : z j ≠ 0) : logClass (z i) = logClass (z j) := by
  by_contra hn
  let _ : Module.Free ℚ V := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr hn)
  rw [map_sub] at hφ
  have zero : ∑ a, ∑ b, delta φ (z a) (z b) = 0 := by
    have eq := statistics (fun p : ι × ι => z p.1 * z p.2 ^ 3)
      (fun p : ι × ι => (z p.1 * z p.2)^2) (monomials z h)
      (fun x => φ (logClass x)^2) (by simp [logClass])
    simp only [Fintype.sum_prod_type] at eq
    simp only [delta, Finset.sum_sub_distrib, eq, sub_self]
  have symm : ∑ a, ∑ b, delta φ (z b) (z a) = 0 := by rw [Finset.sum_comm]; exact zero
  have pos : 0 < ∑ a, ∑ b, (delta φ (z a) (z b) + delta φ (z b) (z a)) := by
    have nn (a b : ℂ) : 0 ≤ delta φ a b + delta φ b a := by
      by_cases ha : a = 0
      · simp [ha, delta]
      by_cases hb : b = 0
      · simp [hb, delta]
      rw [delta_pair φ ha hb]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => nn _ _)
      ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => nn _ _) ⟨j, Finset.mem_univ _, ?_⟩
    rw [delta_pair φ hi hj]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hφ)
  simp only [Finset.sum_add_distrib, zero, symm, add_zero, lt_self_iff_false] at pos

end Moments


section Cuts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Periodic (A : Matrix ι ι ℂ) : Prop :=
  ∀ x ∈ A.charpoly.roots, ∀ y ∈ A.charpoly.roots, x ≠ 0 → y ≠ 0 →
    ∃ k : ℕ, 0 < k ∧ (x / y)^k = 1

/-- It is essential to have the trace identity on positive powers. -/
theorem periodic_of_powers (A : Matrix ι ι ℂ) {m : ℕ} (hm : 0 < m)
    (h : ∀ k : ℕ, 0 < k → traceGap (A^k) m = 0) : Periodic A := by
  obtain ⟨x, hx, hr⟩ := exists_traceSpectrum A
  let z := fun i => x i ^ m
  have van (k : ℕ) (hk : 0 < k) : gap (fun i => z i ^ k) = 0 := by
    have e := h k hk
    rw [traceGap_pow, Nat.mul_comm k, traceGap_eq hx] at e
    simpa only [z, pow_mul] using e
  intro a ha b hb
  rw [hr, Multiset.mem_map] at ha hb
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hb
  intro hi hj
  have ni : z i ≠ 0 := pow_ne_zero m hi
  have nj : z j ≠ 0 := pow_ne_zero m hj
  obtain ⟨k, hk, e⟩ := torsion_of_equal ni nj (no_variance z van i j ni nj)
  exact ⟨m*k, Nat.mul_pos hm hk, by rw [pow_mul, div_pow]; exact e⟩

variable (K : Type*) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

/-- Proposition 3.19, in a form independent of the arity of the cut.
All matrices come from the same number field. Zero and singular transfers
are included. -/
theorem criterion (S : Set (Matrix ι ι ℂ))
    (coeff : ∀ A ∈ S, ∃ M : Matrix ι ι K, M.map (algebraMap K ℂ) = A)
    (mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) :
    (∀ A ∈ S, Periodic A) ↔
      ∀ A ∈ S, traceGap A (Orders.exponent K (Fintype.card ι)) = 0 := by
  constructor
  · rintro h A hA
    obtain ⟨M, rfl⟩ := coeff A hA
    apply traceGap_zero_of_ratio_order _ _ (Orders.exponent_pos (K := K) _)
    exact fun _ ha _ hb na nb => Orders.root_ratio_pow M ha hb (h _ hA _ ha _ hb na nb)
  · intro h A hA
    apply periodic_of_powers A (Orders.exponent_pos (K := K) (Fintype.card ι))
    intro k hk
    apply h
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hA
      | succ k => rw [pow_succ]; exact mul _ (ih (Nat.succ_pos _)) _ hA

end Cuts

end Holant.Framework.Spectral
