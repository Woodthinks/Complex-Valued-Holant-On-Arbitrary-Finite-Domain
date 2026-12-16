import Holant.Residues

/-!
# Arithmetic sizes in the fixed-alphabet reconstruction

All constants depend only on the alphabet model. The input parameter is
the number of vertices plus the number of edges. The integer coefficient
bound is exponential with linear exponent. The sieve and the number of
field evaluations are quadratic, and the field orders are polynomial.
-/

set_option autoImplicit false

noncomputable section

namespace Holant.Bounds

open Integral Reconstruction Residues

variable {D : Type} [DecidableEq D] [Fintype D] {F : Alphabet D} (T : Model F)

/-- A fixed exceptional integer excludes exactly the prime divisors of
the resultant used for squarefree reduction. -/
abbrev bad := (exceptional T).natAbs

def cost : ℕ :=
  2 + (Fintype.card D + T.entryBound + T.mulBound) + bad T + T.denom.natAbs

def slope : ℕ := 2 * (cost T + 2)

def sieve (G : Instance F) : Finset ℕ := goodPrimes (T.bits G (bad T)) (bad T)

private theorem pow_bound {a n b : ℕ} (hb : b ≤ n) : a^b ≤ 2^(a*n) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
    (Nat.pow_le_pow_right (by positivity) hb)

private theorem scalar_bound (a n : ℕ) (hn : 1 ≤ n) : a ≤ 2^(a*n) := by
  simpa only [pow_one] using pow_bound (a := a) hn

private theorem mul_bound {x y a b n : ℕ} (hx : x ≤ 2^(a*n)) (hy : y ≤ 2^(b*n)) :
    x*y ≤ 2^((a+b)*n) := by
  rw [add_mul, pow_add]
  exact Nat.mul_le_mul hx hy

private theorem log_bound {x n : ℕ} (h : x ≤ 2^n) : x.log2 ≤ n := by
  by_cases hx : x = 0
  · simp [hx]
  · exact le_of_not_gt fun hl =>
      ((Nat.log2_self_le hx).trans h).not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hl)

theorem radius_bound (G : Instance F) :
    T.bound G ≤ 2 ^ ((Fintype.card D + T.entryBound + T.mulBound) * (G.size + 1)) := by
  unfold Model.bound radius
  refine mul_bound (mul_bound (pow_bound ?_) (pow_bound ?_)) (pow_bound ?_) <;>
    unfold Diagram.size <;> omega

theorem scaled_bound (G : Instance F) :
    2 * T.bound G * bad T ≤ 2 ^ (cost T * (G.size + 1)) := by
  have h := mul_bound (mul_bound (scalar_bound 2 (G.size + 1) (Nat.succ_pos _))
    (radius_bound T G)) (scalar_bound (bad T) _ (Nat.succ_pos _))
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

theorem bits_linear (G : Instance F) :
    T.bits G (bad T) ≤ (cost T + 1) * (G.size + 1) := by
  have h := log_bound (scaled_bound T G)
  unfold Model.bits
  rw [add_mul, one_mul]
  omega

theorem cutoff_quadratic (G : Instance F) :
    (2 * (T.bits G (bad T) + 1)) ^ 2 ≤ slope T ^ 2 * (G.size + 1)^2 := by
  rw [← mul_pow, slope, mul_assoc]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  have h := bits_linear T G
  rw [add_mul, one_mul] at h
  rw [add_mul, two_mul]
  omega

theorem prime_quadratic (G : Instance F) {p : ℕ} (hp : p ∈ sieve T G) :
    p ≤ slope T ^ 2 * (G.size + 1)^2 :=
  (goodPrimes_mem hp).1.trans (cutoff_quadratic T G)

theorem sieve_quadratic (G : Instance F) :
    (sieve T G).card ≤ slope T ^ 2 * (G.size + 1)^2 := by
  let N := slope T ^ 2 * (G.size + 1)^2
  have h : sieve T G ⊆ Finset.Icc 1 N := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(goodPrimes_mem hp).2.1.pos, prime_quadratic T G hp⟩
  simpa [N] using Finset.card_le_card h

theorem field_polynomial (G : Instance F) {p : ℕ} [Fact p.Prime] (hp : p ∈ sieve T G)
    (q : Factor (K := ZMod p) (reduced T p)) :
    Nat.card (AdjoinRoot q.val) ≤
      slope T ^ (2 * T.poly.natDegree) * (G.size + 1) ^ (2 * T.poly.natDegree) := by
  refine (field_size T q).2.trans ?_
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (prime_quadratic T G hp) _

/-- Number of irreducible factors for a prime in the selected sieve. -/
def factorCount (G : Instance F) (p : ↥(sieve T G)) : ℕ :=
  let : Fact p.val.Prime := ⟨(goodPrimes_mem p.property).2.1⟩
  Fintype.card (Factor (K := ZMod p.val) (reduced T p.val))

theorem field_count_quadratic (G : Instance F) :
    (∑ p : ↥(sieve T G), factorCount T G p) ≤
      slope T ^ 2 * T.poly.natDegree * (G.size + 1)^2 := by
  calc
    _ ≤ ∑ _p : ↥(sieve T G), T.poly.natDegree := by
      apply Finset.sum_le_sum
      intro p _
      let : Fact p.val.Prime := ⟨(goodPrimes_mem p.property).2.1⟩
      exact number_of_fields T (sieve_squarefree T _ p.val p.property)
    _ = (sieve T G).card * T.poly.natDegree := by simp
    _ ≤ _ := by
      rw [mul_right_comm (slope T ^ 2)]
      exact Nat.mul_le_mul_right _ (sieve_quadratic T G)

/-- Nonempty input graphs have an integral output vector of fixed length
and one common denominator. Its entries are the signed CRT coefficients. -/
def coordinate (G : Instance F) (i : T.Index) : ℤ :=
  T.basis.repr (∑ u, ∏ v, T.localValue G u v) i

theorem coordinate_eq_crt (G : Instance F) (hn : 0 < G.vertices) (i : T.Index)
    (y : ∀ p, T.Residue p)
    (hy : ∀ p ∈ sieve T G, y p = T.residue G p) :
    coordinate T G i = centered (sieve T G).toList (goodPrimes_coprime _ _) (T.bound G)
      (T.coefficient y i) := by
  classical
  unfold coordinate
  rw [← T.reconstruct_correct G hn (bad T) (Int.natAbs_ne_zero.mpr (exceptional_ne T)) y hy]
  unfold Model.reconstruct
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [sieve]

theorem coordinate_bound (G : Instance F) (hn : 0 < G.vertices) (i : T.Index) :
    (coordinate T G i).natAbs ≤ T.bound G := by
  let : Nonempty (Fin G.vertices) := Fin.pos_iff_nonempty.mp hn
  have hm : ∀ u v, weight T.basis (T.localValue G u v) ≤ T.entryBound :=
    fun _ _ => T.entry_le _ _
  have h := (coeff_le T.basis _ i).trans (weight_partition T.basis (T.localValue G) T.mul_le hm)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  exact h

theorem denominator_bound (G : Instance F) :
    (T.denom ^ G.vertices).natAbs ≤ 2 ^ (cost T * (G.size + 1)) := by
  rw [Int.natAbs_pow]
  refine (pow_bound (a := T.denom.natAbs) (n := G.size + 1) ?_).trans ?_
  · unfold Diagram.size
    omega
  · exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-- Linear bit bound on the signed integral coordinates and denominator
of an exact representation of the complex output. -/
theorem output_linear (G : Instance F) (hn : 0 < G.vertices) :
    let L := cost T * (G.size + 1) + 1
    (∀ i, (coordinate T G i).natAbs.log2 + 1 ≤ L) ∧
    (T.denom ^ G.vertices).natAbs.log2 + 1 ≤ L ∧
    T.denom ^ G.vertices ≠ 0 ∧
    specialize T.α (∑ i, coordinate T G i • T.basis i) /
      ((T.denom ^ G.vertices : ℤ) : ℂ) = partition G := by
  refine ⟨fun i => ?_, Nat.succ_le_succ (log_bound (denominator_bound T G)),
    pow_ne_zero _ T.denom_ne, ?_⟩
  · apply Nat.succ_le_succ
    apply log_bound
    refine ((coordinate_bound T G hn i).trans (radius_bound T G)).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_right
    unfold cost
    omega
  · unfold coordinate
    rw [T.basis.sum_repr, Int.cast_pow]
    exact T.scaled_partition G

end Holant.Bounds

end
