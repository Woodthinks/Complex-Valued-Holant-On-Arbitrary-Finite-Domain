import Holant.MachineSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Direct construction of a shifted CRT candidate

Fermat powers of the complementary products are coordinate selectors.
All large numbers are handled in binary and all exponents in unary.
This construction is total, even on corrupted input rows.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.CRT

variable {n : ℕ} (p a : Fin n → ℕ)

def modulus := ∏ i, p i

def select (i : Fin n) := (modulus p / p i) ^ (p i - 1)

def candidate (r : ℕ) :=
  (∑ i, (a i + r) * select p i) % modulus p

variable (pr : ∀ i, (p i).Prime) (inj : Function.Injective p)

include pr in
theorem complement (i : Fin n) : modulus p / p i = ∏ j ∈ Finset.univ.erase i, p j := by
  unfold modulus
  rw [← Finset.mul_prod_erase _ p (Finset.mem_univ i),Nat.mul_div_cancel_left _ (pr i).pos]

include pr inj in
theorem at_same (i : Fin n) : select p i ≡ 1 [MOD p i] := by
  apply Nat.ModEq.pow_card_sub_one_eq_one (pr i)
  rw [complement p pr,Nat.coprime_prod_left_iff]
  exact fun j h => (Nat.coprime_primes (pr j) (pr i)).mpr
    (inj.ne (Finset.mem_erase.mp h).1)

include pr in
theorem away (i j : Fin n) (e : i ≠ j) : p j ∣ select p i := by
  apply dvd_pow
  · rw [complement p pr]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm e,Finset.mem_univ _⟩)
  · have h := (pr i).two_le
    omega

include pr inj in
theorem congruent (r : ℕ) (i : Fin n) :
    (∑ j, (a j + r) * select p j) ≡ a i + r [MOD p i] := by
  have same : (a i + r) * select p i ≡ a i + r [MOD p i] := by
    simpa using (at_same p pr inj i).mul_left (a i + r)
  apply Nat.ModEq.trans _ same
  apply Nat.sum_modEq_single (fun h => False.elim (h (Finset.mem_univ _)))
  exact fun j _ e => Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (away p pr j i e) _)

include pr inj in
theorem join {x y : ℕ} (h : ∀ i, x ≡ y [MOD p i]) :
    x ≡ y [MOD modulus p] := by
  suffices g : ∀ s : Finset (Fin n), x ≡ y [MOD (∏ j ∈ s, p j)] from g _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert i s hi ih =>
    have cop : (p i).Coprime (∏ j ∈ s, p j) := by
      rw [Nat.coprime_prod_right_iff]
      exact fun j hj => (Nat.coprime_primes (pr i) (pr j)).mpr
        (inj.ne (fun e => hi (e.symm ▸ hj)))
    rw [Finset.prod_insert hi]
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h i,ih⟩

include pr inj in
theorem correct (r : ℕ) (z : ℤ) (small : z.natAbs ≤ r)
    (wide : 2*r < 2^n) (agree : ∀ i, z ≡ (a i : ℤ) [ZMOD (p i : ℤ)]) :
    candidate p a r = (z+r).toNat := by
  have h : (∑ i, (a i + r) * select p i) ≡ (z+r).toNat [MOD modulus p] := by
    apply join p pr inj
    intro i
    apply (congruent p a pr inj r i).trans
    apply Nat.ModEq.symm
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg (by omega),Int.natCast_add]
    exact (agree i).add_right _
  have m : 2^n ≤ modulus p := by
    simpa [modulus] using Finset.prod_le_prod (s := Finset.univ) (f := fun _ => 2) (g := p)
      (fun i _ => (pr i).two_le)
  exact Eq.trans h (Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega) (wide.trans_le m)))

end Holant.Oracle.CRT
