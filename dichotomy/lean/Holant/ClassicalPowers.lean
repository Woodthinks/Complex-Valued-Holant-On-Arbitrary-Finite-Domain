import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

/-!
# A finite moment test

Collect equal nonzero monomial values before applying the Vandermonde matrix.
This single lemma supplies both the bounded common power and the preservation
of polynomial identities under multiplicative valuation deformation.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

variable {X K : Type} [Fintype X] [Field K]

/-- If the first |X| positive moments vanish, the coefficient on every nonzero
value vanishes after equal values have been collected. -/
theorem moment_fibers (f c : X → K)
    (h : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → ∑ x, c x * f x ^ n = 0)
    (y : Set.range f) (hy : y.val ≠ 0) [DecidableEq (Set.range f)] :
    (∑ x : {x // Set.rangeFactorization f x = y}, c x.val) = 0 := by
  classical
  let e := (Fintype.equivFin (Set.range f)).symm
  let z := fun y : Set.range f => ∑ x : {x // Set.rangeFactorization f x = y}, c x.val
  let v := fun j => z (e j) * (e j).val
  have hz : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j => (e j).val) (Subtype.val_injective.comp e.injective)
    intro i
    have hb : i.val+1 ≤ Fintype.card X :=
      (Nat.succ_le_of_lt i.isLt).trans (Fintype.card_range_le f)
    calc
      _ = ∑ a : Set.range f, ∑ x : {x // Set.rangeFactorization f x = a},
          c x.val * f x.val ^ (i.val+1) := by
        apply Fintype.sum_equiv e
        intro j
        simp only [v,z,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        have he : f x.val = (e j).val := congrArg Subtype.val x.property
        rw [he,mul_assoc,pow_succ']
      _ = ∑ x : X, c x * f x ^ (i.val+1) :=
        Fintype.sum_fiberwise (Set.rangeFactorization f) (fun x => c x * f x ^ (i.val+1))
      _ = 0 := h _ (Nat.succ_pos _) hb
  have he := congrFun hz (e.symm y)
  change z (e (e.symm y)) * (e (e.symm y)).val = 0 at he
  rw [e.apply_symm_apply] at he
  exact (mul_eq_zero.mp he).resolve_right hy

/-- Every zero-preserving function of the monomial values obeys the same
linear identity. -/
theorem moments_transfer (f c : X → K)
    (h : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → ∑ x, c x * f x ^ n = 0)
    (g : K → K) (hg : g 0 = 0) : ∑ x, c x * g (f x) = 0 := by
  classical
  rw [← Fintype.sum_fiberwise (Set.rangeFactorization f)]
  apply Finset.sum_eq_zero
  intro y _
  have he (x : {x // Set.rangeFactorization f x = y}) :
      f x.val = y.val := congrArg Subtype.val x.property
  simp_rw [he]
  rw [← Finset.sum_mul]
  by_cases hy : y.val = 0
  · rw [hy,hg,mul_zero]
  · rw [moment_fibers f c h y hy,zero_mul]

/-- A finite sequence with at least one nonzero entry has a nonzero positive
power sum among the first |X|, as long as multiplicities survive in the field. -/
theorem power_sum_ne (f : X → K) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → (n : K) ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card X ∧ ∑ x, f x ^ n ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨x,hx⟩ := hf
  let y := Set.rangeFactorization f x
  let A := {u // Set.rangeFactorization f u = y}
  have hn : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨x,rfl⟩⟩
  have hl : Fintype.card A ≤ Fintype.card X := Fintype.card_le_of_injective _
    (Subtype.val_injective (p := fun u => Set.rangeFactorization f u = y))
  have h := moment_fibers f (fun _ => 1) (by
    intro n hp hs
    simpa only [one_mul] using hz n hp hs) y hx
  exact hc _ hn hl (by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using h)

theorem power_sum_ne_zero [CharZero K] (f : X → K) (hf : ∃ x, f x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card X ∧ ∑ x, f x ^ n ≠ 0 :=
  power_sum_ne f hf (fun _ h _ => Nat.cast_ne_zero.mpr h.ne')

end Holant.ClassicalSum

