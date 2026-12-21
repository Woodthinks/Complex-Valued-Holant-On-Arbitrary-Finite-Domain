import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Arithmetic reconstruction for exact contractions

This formalizes the coefficient bound and centered CRT step in §6
of *A Dichotomy for Complex-Valued Holant Problems on Every Finite Domain*.
The quadratic sieve excludes the prime divisors of an input integer B.
The centered decoder is executable. The final theorem `recover_order`
expresses the exact contraction in a monogenic order using only the reduced
contractions. Their efficient evaluation is a separate problem.
-/

namespace Holant.Reconstruction

set_option autoImplicit false

/-- Shift each residue by the common radius so the CRT representative lies
between zero and twice the radius, then undo the shift. -/
def centered (P : List ℕ) (co : P.Pairwise Nat.Coprime)
    (radius : ℕ) (a : ℕ → ℕ) : ℤ :=
  ((Nat.chineseRemainderOfList (fun p => a p + radius) id P co).val : ℤ) - radius

/-- The moduli need only be positive and pairwise coprime.
In particular the argument works with any list of distinct good primes. -/
theorem centered_correct (P : List ℕ) (co : P.Pairwise Nat.Coprime)
    (pos : ∀ p ∈ P, p ≠ 0) (radius : ℕ) (wide : 2 * radius < P.prod)
    (a : ℕ → ℕ) (z : ℤ) (small : |z| ≤ (radius : ℤ))
    (agree : ∀ p ∈ P, z ≡ (a p : ℤ) [ZMOD (p : ℤ)]) :
    centered P co radius a = z := by
  obtain ⟨lo, hi⟩ := abs_le.mp small
  have hn : 0 ≤ z + (radius : ℤ) := by omega
  have hw : (z + (radius : ℤ)).toNat < (P.map id).prod := by
    simp only [List.map_id_fun]
    refine lt_of_le_of_lt ?_ wide
    apply Int.toNat_le.mpr
    rw [two_mul, Int.natCast_add]
    exact add_le_add_left hi _
  have hc : ∀ p ∈ P, (z + (radius : ℤ)).toNat ≡ a p + radius [MOD id p] := by
    intro p hp
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg hn, Int.natCast_add]
    exact (agree p hp).add_right radius
  have h := Nat.chineseRemainderOfList_modEq_unique (fun p => a p + radius) id P co hc
  have hlt := Nat.chineseRemainderOfList_lt_prod (fun p => a p + radius) id P co pos
  unfold centered
  rw [← h.eq_of_lt_of_lt hw hlt, Int.toNat_of_nonneg hn]
  exact add_sub_cancel_right _ _

theorem centered_unique (P : List ℕ) (co : P.Pairwise Nat.Coprime)
    (pos : ∀ p ∈ P, p ≠ 0) (radius : ℕ) (wide : 2 * radius < P.prod)
    (a : ℕ → ℕ) (x y : ℤ) (hx : |x| ≤ (radius : ℤ)) (hy : |y| ≤ (radius : ℤ))
    (px : ∀ p ∈ P, x ≡ (a p : ℤ) [ZMOD (p : ℤ)])
    (py : ∀ p ∈ P, y ≡ (a p : ℤ) [ZMOD (p : ℤ)]) : x = y :=
  (centered_correct P co pos radius wide a x hx px).symm.trans
    (centered_correct P co pos radius wide a y hy py)

/-! ## A quadratic sieve after excluding bad primes -/

section Sieve

open Nat

/-- An elementary counting consequence of Chebyshev's lcm estimate. -/
theorem enough_primes (h : ℕ) : h ≤ (primesLE ((2 * (h + 1)) ^ 2)).card := by
  let k := 2 * (h + 1)
  let n := k ^ 2
  have hn : n ≠ 0 := by unfold n k; positivity
  have hl : lcmUpto n ≤ (n+1) ^ (primesLE n).card := by
    rw [lcmUpto_eq_prod_pow_log, ← Finset.prod_const]
    exact Finset.prod_le_prod fun p _ =>
      (Nat.pow_log_le_self p hn).trans (Nat.le_succ _)
  have hk : n + 1 ≤ (2 ^ k)^2 := by
    calc
      _ ≤ (k + 1)^2 := by unfold n; rw [sq, sq, add_mul, mul_add, one_mul, mul_one]; omega
      _ ≤ _ := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)) _
  have hh : 2 ^ n ≤ 2 ^ ((k * 2) * ((primesLE n).card + 1)) := by
    calc
      _ ≤ (n + 1) * lcmUpto n := Chebyshev.two_pow_le_mul_lcmUpto n
      _ ≤ (n + 1) * (n + 1) ^ (primesLE n).card := Nat.mul_le_mul_left _ hl
      _ = (n+1)^((primesLE n).card + 1) := by rw [pow_succ, mul_comm]
      _ ≤ ((2^k)^2)^((primesLE n).card + 1) := Nat.pow_le_pow_left hk _
      _ = _ := by rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc k 2]
  have hu : k * k ≤ k * (2 * ((primesLE n).card + 1)) := by
    rw [← sq, ← mul_assoc]
    exact le_of_not_gt fun hlt => hh.not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)
  have h' := Nat.le_of_mul_le_mul_left hu (by unfold k; positivity)
  change h ≤ (primesLE n).card
  unfold k at h'
  omega

/-- Remove the prime divisors of the exceptional integer B. -/
def goodPrimes (h B : ℕ) := (primesLE ((2 * (h + 1)) ^ 2)).filter fun p => ¬ p ∣ B

theorem goodPrimes_mem {h B p : ℕ} (hp : p ∈ goodPrimes h B) :
    p ≤ (2 * (h+1))^2 ∧ p.Prime ∧ ¬p ∣ B := by
  obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hp
  exact ⟨(mem_primesLE.mp hp).1, prime_of_mem_primesLE hp, hx⟩

theorem goodPrimes_coprime (h B : ℕ) : (goodPrimes h B).toList.Pairwise Nat.Coprime := by
  refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
  intro p q hp hq hne
  exact (Nat.coprime_primes (goodPrimes_mem (Finset.mem_toList.mp hp)).2.1
    (goodPrimes_mem (Finset.mem_toList.mp hq)).2.1).mpr hne

/-- Sieving to a quadratic bound in the bit length of twice the radius
times B suffices, even after excluding every prime divisor of B. -/
theorem goodPrimes_wide (h B R : ℕ) (hB : B ≠ 0) (bits : 2 * R * B < 2 ^ h) :
    2 * R < (goodPrimes h B).toList.prod := by
  let S := primesLE ((2 * (h + 1)) ^ 2)
  have he : (∏ p ∈ S with p ∣ B, p) ≤ B := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hB)
    refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_) (Nat.prod_primeFactors_dvd B)
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨prime_of_mem_primesLE hp, hd, hB⟩
  rw [Finset.prod_toList]
  apply Nat.lt_of_mul_lt_mul_right (a := B)
  calc
    _ < 2 ^ h := bits
    _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by decide) (enough_primes h)
    _ = ∏ _ ∈ S, 2 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => (prime_of_mem_primesLE hp).two_le
    _ = (∏ p ∈ S with p ∣ B, p) * (∏ p ∈ goodPrimes h B, p) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ B) id).symm
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ he


theorem goodPrimes_pos (h B : ℕ) : ∀ p ∈ (goodPrimes h B).toList, p ≠ 0 :=
  fun _ hp => (goodPrimes_mem (Finset.mem_toList.mp hp)).2.1.ne_zero

/-- The bit parameter is chosen directly from the size bound and
the exceptional integer. -/
theorem sieve_centered (B R : ℕ) (hB : B ≠ 0) (a : ℕ → ℕ) (z : ℤ)
    (small : |z| ≤ (R : ℤ))
    (agree : ∀ p : ℕ, p ≤ (2 * ((2 * R * B).log2 + 1 + 1)) ^ 2 → p.Prime →
      ¬ p ∣ B → z ≡ (a p : ℤ) [ZMOD (p : ℤ)]) :
    centered (goodPrimes ((2 * R * B).log2 + 1) B).toList
      (goodPrimes_coprime _ _) R a = z := by
  apply centered_correct _ _ (goodPrimes_pos _ _) _ (goodPrimes_wide _ _ _ hB Nat.lt_log2_self)
    _ _ small
  intro p hp
  obtain ⟨hle, hprime, hd⟩ := goodPrimes_mem (Finset.mem_toList.mp hp)
  exact agree p hle hprime hd

end Sieve


section Height

variable {ι A : Type*} [Fintype ι] [CommRing A] (b : Module.Basis ι ℤ A)

/-- The coefficient ℓ¹ norm in a specified integral basis. -/
noncomputable def weight (x : A) : ℤ := ∑ i, |b.repr x i|

theorem weight_nonneg (x : A) : 0 ≤ weight b x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_le (x : A) (i : ι) : |b.repr x i| ≤ weight b x :=
  Finset.single_le_sum (f := fun j => |b.repr x j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

theorem weight_sum {α : Type*} [Fintype α] (f : α → A) :
    weight b (∑ i, f i) ≤ ∑ i, weight b (f i) := by
  unfold weight
  rw [map_sum, Finset.sum_comm (s := (Finset.univ : Finset α))]
  exact Finset.sum_le_sum fun i _ => by
    rw [Finsupp.finsetSum_apply]
    exact Finset.abs_sum_le_sum_abs _ _

theorem weight_smul (z : ℤ) (x : A) : weight b (z • x) = |z| * weight b x := by
  unfold weight
  simp only [map_smul, Finsupp.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_id, abs_mul, Finset.mul_sum]

/-- Bounding the finitely many products of basis vectors suffices. -/
theorem weight_mul {C : ℤ} (hc : ∀ i j, weight b (b i * b j) ≤ C) (x y : A) :
    weight b (x * y) ≤ weight b x * weight b y * C := by
  have expand : x * y = ∑ i, ∑ j, (b.repr x i * b.repr y j) • (b i * b j) := by
    calc
      _ = (∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j) := by
          rw [b.sum_repr x, b.sum_repr y]
      _ = _ := by
          rw [Finset.sum_mul_sum]
          simp only [mul_smul_comm, smul_smul, mul_comm]
  rw [expand]
  refine (weight_sum b _).trans ?_
  conv_rhs => unfold weight; rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine (weight_sum b _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [weight_smul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hc i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- A nonempty product costs exactly one multiplication constant per join. -/
theorem weight_prod {V : Type*} (s : Finset V) (hs : s.Nonempty)
    (f : V → A) {C M : ℕ} (hc : ∀ i j, weight b (b i * b j) ≤ C)
    (hm : ∀ v, weight b (f v) ≤ M) :
    weight b (∏ v ∈ s, f v) ≤ (M : ℤ) ^ s.card * (C : ℤ) ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    by_cases h : s.Nonempty
    · have hs' : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr h)
      calc
        _ ≤ weight b (f a) * weight b (∏ v ∈ s, f v) * (C : ℤ) := weight_mul b hc _ _
        _ ≤ M * ((M : ℤ)^s.card * (C : ℤ)^(s.card-1)) * C :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hm a) (ih h) (weight_nonneg b _) (Int.natCast_nonneg _))
              (Int.natCast_nonneg _)
        _ = _ := by
          rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, mul_assoc _ ((C : ℤ) ^ _) _,
            ← pow_succ, hs']
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simpa using hm a

variable {D E V : Type*} [Fintype D] [Fintype E] [DecidableEq E] [Fintype V] [Nonempty V]

/-- Radius from the arithmetic reconstruction lemma for `m` edges and `n` vertices. -/
def radius (d m n M C : ℕ) := d^m * M^n * C^(n-1)

/-- A tensor entry may depend on any subset of the incident edge assignment.
This bound only uses the cardinalities of the assignment space and vertex set. -/
theorem weight_partition (f : (E → D) → V → A) {C M : ℕ}
    (hc : ∀ i j, weight b (b i * b j) ≤ C) (hm : ∀ x v, weight b (f x v) ≤ M) :
    weight b (∑ x, ∏ v, f x v) ≤
      (radius (Fintype.card D) (Fintype.card E) (Fintype.card V) M C : ℤ) := by
  refine (weight_sum b _).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (E → D))
    (fun x => weight b (∏ v, f x v)) ((M:ℤ)^Fintype.card V * (C:ℤ)^(Fintype.card V - 1))
    (fun x _ => by
      simpa only [Finset.card_univ] using weight_prod b Finset.univ Finset.univ_nonempty (f x) hc (hm x))
  refine h.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
  simp only [radius, Int.natCast_mul, Int.natCast_pow, mul_assoc, le_refl]

/-- Recover the exact contraction from a table of coefficient residues. -/
theorem reconstruct_partition (f : (E → D) → V → A) {C M : ℕ}
    (hc : ∀ i j, weight b (b i * b j) ≤ C) (hm : ∀ x v, weight b (f x v) ≤ M)
    (P : List ℕ) (co : P.Pairwise Nat.Coprime) (pos : ∀ p ∈ P, p ≠ 0)
    (wide : 2 * radius (Fintype.card D) (Fintype.card E) (Fintype.card V) M C < P.prod)
    (a : ι → ℕ → ℕ)
    (agree : ∀ i, ∀ p ∈ P, b.repr (∑ x, ∏ v, f x v) i ≡ (a i p : ℤ) [ZMOD (p:ℤ)]) :
    (∑ i, centered P co (radius (Fintype.card D) (Fintype.card E) (Fintype.card V) M C)
      (a i) • b i) = ∑ x, ∏ v, f x v := by
  let z := ∑ x, ∏ v, f x v
  calc
    _ = ∑ i, b.repr z i • b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [centered_correct P co pos _ wide (a i) (b.repr z i)
        ((coeff_le b z i).trans (weight_partition b f hc hm)) (agree i)]
    _ = _ := b.sum_repr z

/-- Specialization to the order ℤ[X]/(g). Residues refer to coefficients of
the remainder of degree below the degree of the monic polynomial. -/
theorem reconstruct_monogenic {g : Polynomial ℤ} (hg : g.Monic)
    (f : (E → D) → V → AdjoinRoot g) {C M : ℕ}
    (hc : ∀ i j, weight (AdjoinRoot.powerBasisAux' hg)
      (AdjoinRoot.powerBasisAux' hg i * AdjoinRoot.powerBasisAux' hg j) ≤ C)
    (hm : ∀ x v, weight (AdjoinRoot.powerBasisAux' hg) (f x v) ≤ M)
    (P : List ℕ) (co : P.Pairwise Nat.Coprime) (pos : ∀ p ∈ P, p ≠ 0)
    (wide : 2 * radius (Fintype.card D) (Fintype.card E) (Fintype.card V) M C < P.prod)
    (a : Fin g.natDegree → ℕ → ℕ)
    (agree : ∀ i : Fin g.natDegree, ∀ p ∈ P,
      (AdjoinRoot.modByMonicHom hg (∑ x, ∏ v, f x v)).coeff i ≡ (a i p : ℤ) [ZMOD (p:ℤ)]) :
    (∑ i, centered P co (radius (Fintype.card D) (Fintype.card E) (Fintype.card V) M C)
      (a i) • AdjoinRoot.powerBasisAux' hg i) = ∑ x, ∏ v, f x v := by
  apply reconstruct_partition (AdjoinRoot.powerBasisAux' hg) f hc hm P co pos wide a
  intro i p hp
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  exact agree i p hp

omit [Nonempty V] in
/-- After reconstruction, send the order to the target field and divide by
the common denominator once per vertex. -/
theorem clear_denominator {K : Type*} [Field K] (φ : A →+* K)
    (c : K) (hc : c ≠ 0) (f : (E → D) → V → A) (w : (E → D) → V → K)
    (hf : ∀ x v, φ (f x v) = c * w x v) :
    φ (∑ x, ∏ v, f x v) / c ^ Fintype.card V = ∑ x, ∏ v, w x v := by
  apply (div_eq_iff (pow_ne_zero _ hc)).mpr
  rw [map_sum, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_prod, hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Both endpoints of the signed interval are included. -/
example : centered [3, 5] (by decide) 7 (fun p => if p = 3 then 2 else 3) = -7 := by
  apply centered_correct _ _ (by decide) _ (by decide) _ _ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

example : centered [3, 5] (by decide) 7 (fun p => if p = 3 then 1 else 2) = 7 := by
  apply centered_correct _ _ (by decide) _ (by decide) _ _ (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

omit [Nonempty V] in
/-- Polynomial reduction, taking the contraction and reading any coefficient
commute with changing the ground ring. -/
theorem residue_coeff {g : Polynomial ℤ} (hg : g.Monic) {S : Type*} [CommRing S]
    (φ : ℤ →+* S) (f : (E → D) → V → AdjoinRoot g) (i : ℕ) :
    φ ((AdjoinRoot.modByMonicHom hg (∑ x, ∏ v, f x v)).coeff i) =
      (AdjoinRoot.modByMonicHom (hg.map φ)
        (∑ x, ∏ v, AdjoinRoot.map φ g (g.map φ) dvd_rfl (f x v))).coeff i := by
  have h (z : AdjoinRoot g) :
      (AdjoinRoot.modByMonicHom hg z).map φ =
      AdjoinRoot.modByMonicHom (hg.map φ) (AdjoinRoot.map φ g (g.map φ) dvd_rfl z) := by
    induction z using AdjoinRoot.induction_on with
    | ih t =>
      rw [AdjoinRoot.modByMonicHom_mk, Polynomial.map_modByMonic φ hg]
      rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
        ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.modByMonicHom_mk]
  rw [← Polynomial.coeff_map, h, map_sum]
  simp only [map_prod]

/-- A single coefficient from the contraction computed entirely in
(ℤ/pℤ)[X]/(g mod p). -/
noncomputable def modularCoeff {g : Polynomial ℤ} (hg : g.Monic)
    (f : (E → D) → V → AdjoinRoot g) (i p : ℕ) : ZMod p :=
  let φ := Int.castRingHom (ZMod p)
  (AdjoinRoot.modByMonicHom (hg.map φ)
    (∑ x, ∏ v, AdjoinRoot.map φ g (g.map φ) dvd_rfl (f x v))).coeff i

omit [Nonempty V] in
theorem modularCoeff_correct {g : Polynomial ℤ} (hg : g.Monic)
    (f : (E → D) → V → AdjoinRoot g) (i p : ℕ) (hp : p ≠ 0) :
    (AdjoinRoot.modByMonicHom hg (∑ x, ∏ v, f x v)).coeff i ≡
      ((modularCoeff hg f i p).val : ℤ) [ZMOD (p : ℤ)] := by
  let : NeZero p := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact residue_coeff hg (Int.castRingHom (ZMod p)) f i

/-- Reconstruction from good-prime contractions. B is a positive integer
divisible by every excluded prime, for instance the absolute discriminant
times the product of the finitely many exceptional characteristics.
Each coefficient is recovered from the reduced contractions alone. -/
theorem recover_order {g : Polynomial ℤ} (hg : g.Monic)
    (f : (E → D) → V → AdjoinRoot g) {C M : ℕ}
    (hc : ∀ i j, weight (AdjoinRoot.powerBasisAux' hg)
      (AdjoinRoot.powerBasisAux' hg i * AdjoinRoot.powerBasisAux' hg j) ≤ C)
    (hm : ∀ x v, weight (AdjoinRoot.powerBasisAux' hg) (f x v) ≤ M)
    (B : ℕ) (hB : B ≠ 0) :
    let R := radius (Fintype.card D) (Fintype.card E) (Fintype.card V) M C
    let h := (2 * R * B).log2 + 1
    (∑ i : Fin g.natDegree, centered (goodPrimes h B).toList (goodPrimes_coprime _ _) R
      (fun p => (modularCoeff hg f i p).val) • AdjoinRoot.powerBasisAux' hg i) =
      ∑ x, ∏ v, f x v := by
  intro R h
  apply reconstruct_monogenic hg f hc hm (goodPrimes h B).toList
    (goodPrimes_coprime _ _) (goodPrimes_pos _ _)
    (goodPrimes_wide _ _ _ hB Nat.lt_log2_self)
    (fun i p => (modularCoeff hg f i p).val)
  intro i p hp
  exact modularCoeff_correct hg f i p (goodPrimes_pos _ _ p hp)

end Height
end Holant.Reconstruction

