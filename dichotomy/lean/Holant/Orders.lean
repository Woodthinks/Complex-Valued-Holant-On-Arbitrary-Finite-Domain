import Holant.Spectrum
import Holant.Coordinates
import Holant.Covers
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith

/-!
# Uniform order bounds for two-wire transfers

The degree bound is the product of the field degree and the squared matrix
size. Prime powers control the orders of the cyclotomic roots. The factorial
of the resulting bound supplies a common exponent for every ordinary gadget
over a fixed alphabet, irrespective of the number of its internal vertices.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Orders

open Polynomial IntermediateField Module
open scoped IntermediateField

/-- The totient estimate, with the stronger odd version needed for the
coprime product induction. -/
theorem totient_bound (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_pow]
      have ht := hp.two_le
      have hs : p ^ n ≤ (p ^ n) ^ 2 := by
        have : 0 < p ^ n := pow_pos hp.pos n
        nlinarith
      constructor
      · rw [mul_left_comm]
        have h1 : 1 ≤ p - 1 := by omega
        have h2 : p - 1 ≤ (p - 1)^2 := by nlinarith
        exact Nat.mul_le_mul hs (by omega)
      · intro h
        have hne : p ≠ 2 := fun he => h (he ▸ dvd_mul_left p (p ^ n))
        have h3 : 3 ≤ p := by omega
        have h2 : 2 * (p - 1) ≤ (p - 1)^2 := by
          rw [sq]
          exact Nat.mul_le_mul_right _ (by omega)
        exact Nat.mul_le_mul hs (by omega)
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · by_cases h : 2 ∣ a
      · have hn : ¬2 ∣ b := by
          intro he
          have hd := Nat.dvd_gcd h he
          rw [hab.gcd_eq_one] at hd
          omega
        rw [← mul_assoc]
        exact Nat.mul_le_mul ha.1 (hb.2 hn)
      · rw [mul_left_comm]
        exact Nat.mul_le_mul (ha.2 h) hb.1
    · intro hn
      exact Nat.mul_le_mul (ha.2 (fun h => hn (dvd_mul_of_dvd_left h b)))
        (hb.2 (fun h => hn (dvd_mul_of_dvd_right h a)))

theorem torsion_order_le (z : ℂ) (n : ℕ) (hd : (minpoly ℚ z).natDegree ≤ n)
    (ht : ∃ k : ℕ, 0 < k ∧ z ^ k = 1) : 0 < orderOf z ∧ orderOf z ≤ 2 * n ^ 2 := by
  have hp := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ht)
  rw [← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf z) hp, natDegree_cyclotomic] at hd
  exact ⟨hp, (totient_bound _).1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2))⟩

variable {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
theorem root_degree (A : Matrix ι ι K) {x : ℂ}
    (hx : x ∈ (A.map (algebraMap K ℂ)).charpoly.roots) :
    IsIntegral K x ∧ finrank K K⟮x⟯ ≤ Fintype.card ι := by
  rw [Matrix.charpoly_map] at hx
  have he := Polynomial.isRoot_of_mem_roots hx
  rw [IsRoot.def, eval_map, ← aeval_def] at he
  have h : IsIntegral K x := ⟨A.charpoly, Matrix.charpoly_monic A, he⟩
  refine ⟨h, ?_⟩
  rw [IntermediateField.adjoin.finrank h, ← Matrix.charpoly_natDegree_eq_dim A]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x he) (Matrix.charpoly_monic A).ne_zero

variable [FiniteDimensional ℚ K]

/-- A ratio lies in the compositum of the two simple root extensions. -/
theorem ratio_degree (A : Matrix ι ι K) {x y : ℂ}
    (hx : x ∈ (A.map (algebraMap K ℂ)).charpoly.roots)
    (hy : y ∈ (A.map (algebraMap K ℂ)).charpoly.roots) :
    (minpoly ℚ (x / y)).natDegree ≤ finrank ℚ K * (Fintype.card ι) ^ 2 := by
  obtain ⟨ix, dx⟩ := root_degree A hx
  obtain ⟨iy, dy⟩ := root_degree A hy
  let S : IntermediateField K ℂ := K⟮x⟯ ⊔ K⟮y⟯
  let : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional ix
  let : FiniteDimensional K K⟮y⟯ := IntermediateField.adjoin.finiteDimensional iy
  let : FiniteDimensional K S := IntermediateField.finiteDimensional_sup _ _
  let : FiniteDimensional ℚ S := FiniteDimensional.trans ℚ K S
  have hxs : x ∈ S := (show K⟮x⟯ ≤ S from le_sup_left) (mem_adjoin_simple_self K x)
  have hys : y ∈ S := (show K⟮y⟯ ≤ S from le_sup_right) (mem_adjoin_simple_self K y)
  let z : S := ⟨x / y, S.div_mem hxs hys⟩
  let f : S →ₐ[ℚ] ℂ := S.val.restrictScalars ℚ
  have hm : minpoly ℚ (x / y) = minpoly ℚ z := minpoly.algHom_eq f f.injective z
  rw [hm]
  refine (minpoly.natDegree_le z).trans ?_
  rw [← Module.finrank_mul_finrank ℚ K S, sq]
  exact Nat.mul_le_mul_left _ ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul dx dy))

/-- The bound depends on the number field and transfer dimension alone. -/
def orderBound (K : Type*) [Field K] [CharZero K] (d : ℕ) : ℕ :=
  2 * (finrank ℚ K * d ^ 2) ^ 2

theorem root_ratio_order (A : Matrix ι ι K) {x y : ℂ}
    (hx : x ∈ (A.map (algebraMap K ℂ)).charpoly.roots)
    (hy : y ∈ (A.map (algebraMap K ℂ)).charpoly.roots)
    (ht : ∃ k : ℕ, 0 < k ∧ (x / y) ^ k = 1) :
    0 < orderOf (x / y) ∧ orderOf (x / y) ≤ orderBound K (Fintype.card ι) :=
  torsion_order_le _ _ (ratio_degree A hx hy) ht

/-- One prescribed positive exponent works for every transfer of the
given dimension over the given field. -/
def exponent (K : Type*) [Field K] [CharZero K] (d : ℕ) : ℕ :=
  (orderBound K d).factorial

omit [FiniteDimensional ℚ K] [Algebra K ℂ] in
theorem exponent_pos (d : ℕ) : 0 < exponent K d :=
  Nat.factorial_pos _

theorem root_ratio_pow (A : Matrix ι ι K) {x y : ℂ}
    (hx : x ∈ (A.map (algebraMap K ℂ)).charpoly.roots)
    (hy : y ∈ (A.map (algebraMap K ℂ)).charpoly.roots)
    (ht : ∃ k : ℕ, 0 < k ∧ (x / y) ^ k = 1) :
    (x / y) ^ exponent K (Fintype.card ι) = 1 := by
  obtain ⟨hp, hb⟩ := root_ratio_order A hx hy ht
  obtain ⟨l, hl⟩ := Nat.dvd_factorial hp hb
  rw [exponent, hl, pow_mul, pow_orderOf_eq_one, one_pow]

/-- The polynomial witness supplies a non-torsion ratio without any
bound on orders as an input. -/
theorem nontorsion_of_traceGap (A : Matrix ι ι K)
    (hn : Spectrum.traceGap (A.map (algebraMap K ℂ)) (exponent K (Fintype.card ι)) ≠ 0) :
    ∃ x ∈ (A.map (algebraMap K ℂ)).charpoly.roots,
      ∃ y ∈ (A.map (algebraMap K ℂ)).charpoly.roots,
        x ≠ 0 ∧ y ≠ 0 ∧ ∀ k : ℕ, 0 < k → (x / y) ^ k ≠ 1 := by
  obtain ⟨x, hx, y, hy, nx, ny, h⟩ := Spectrum.exists_root_ratio_ne_one _ _
    (exponent_pos (K := K) _) hn
  exact ⟨x, hx, y, hy, nx, ny, fun k hk he => h (root_ratio_pow A hx hy ⟨k, hk, he⟩)⟩

section Gadgets

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

/-- Bending ab,dc uses the ordered tensor value F(a,b,c,d). -/
def transfer (G : Gadget F) : Matrix (D × D) (D × D) ℂ :=
  Matrix.of fun r s => G.eval (Cover.args r.1 r.2 s.2 s.1)

def transferOver (G : Gadget F) : Matrix (D × D) (D × D) (Coordinates.subfield F) :=
  Matrix.of fun r s => ⟨transfer G r s,
    Coordinates.eval_mem G (Cover.args r.1 r.2 s.2 s.1)⟩

theorem transfer_eq (G : Gadget F) :
    (transferOver G).map (algebraMap (Coordinates.subfield F) ℂ) = transfer G := rfl

/-- Only the alphabet enters the common exponent. -/
def commonExponent (F : Alphabet D) : ℕ :=
  exponent (Coordinates.subfield F) (Fintype.card (D × D))

omit [DecidableEq D] in
theorem commonExponent_pos (F : Alphabet D) : 0 < commonExponent F :=
  exponent_pos _

theorem transfer_ratio_pow (G : Gadget F) {x y : ℂ}
    (hx : x ∈ (transfer G).charpoly.roots) (hy : y ∈ (transfer G).charpoly.roots)
    (ht : ∃ k : ℕ, 0 < k ∧ (x / y) ^ k = 1) :
    (x / y) ^ commonExponent F = 1 :=
  root_ratio_pow (transferOver G) hx hy ht

theorem transfer_gap_zero (G : Gadget F)
    (ht : ∀ x ∈ (transfer G).charpoly.roots, ∀ y ∈ (transfer G).charpoly.roots,
      x ≠ 0 → y ≠ 0 → ∃ k : ℕ, 0 < k ∧ (x / y) ^ k = 1) :
    Spectrum.traceGap (transfer G) (commonExponent F) = 0 := by
  apply Spectrum.traceGap_zero_of_ratio_order _ _ (commonExponent_pos F)
  intro x hx y hy nx ny
  exact transfer_ratio_pow G hx hy (ht x hx y hy nx ny)

theorem transfer_nontorsion (G : Gadget F)
    (hn : Spectrum.traceGap (transfer G) (commonExponent F) ≠ 0) :
    ∃ x ∈ (transfer G).charpoly.roots, ∃ y ∈ (transfer G).charpoly.roots,
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ k : ℕ, 0 < k → (x / y) ^ k ≠ 1 :=
  nontorsion_of_traceGap (transferOver G) hn

/-- The positive-exponent spectral obstruction specializes to an actual
ordinary diagram over a fixed alphabet. -/
theorem nontorsion_gadget
    (h : ∀ m : ℕ, 0 < m → ∃ G : Gadget F, Spectrum.traceGap (transfer G) m ≠ 0) :
    ∃ G : Gadget F, ∃ x ∈ (transfer G).charpoly.roots, ∃ y ∈ (transfer G).charpoly.roots,
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ k : ℕ, 0 < k → (x / y) ^ k ≠ 1 := by
  obtain ⟨G, hG⟩ := h (commonExponent F) (commonExponent_pos F)
  exact ⟨G, transfer_nontorsion G hG⟩

end Gadgets

end Holant.Orders