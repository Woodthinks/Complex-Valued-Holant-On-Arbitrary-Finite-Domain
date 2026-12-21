import Framework.Separation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Prime-character cancellation of multiplicities, including arbitrary
trace fibres and the recovery of the surviving summands. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Separation
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

/-- Corollary on cancellation at a prime character. The integer count
of each type is a multiplicity, not a residue class. -/
theorem cancel_iff (hζ : IsPrimitiveRoot ζ p) (m : Fin p → ℕ) :
    (∑ a : Fin p, (m a : ℂ) * ζ ^ (a : ℕ)) = 0 ↔ ∀ a b, m a = m b := by
  have hp' := hp.out
  let _ : NeZero p := ⟨hp'.ne_zero⟩
  constructor
  · intro h
    let P : ℚ[X] := ∑ i : Fin p, C (m i : ℚ) * X ^ (i : ℕ)
    have he : aeval ζ P = 0 := by simpa [P] using h
    have hd : cyclotomic p ℚ ∣ P := by
      rw [hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp'.pos)]
      exact minpoly.dvd ℚ ζ he
    have deg : P.natDegree ≤ (cyclotomic p ℚ).natDegree := by
      rw [natDegree_cyclotomic,Nat.totient_prime hp']
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      exact Nat.le_sub_one_of_lt i.isLt
    obtain ⟨q,hq⟩ := hd
    have h0 : q.natDegree = 0 := by
      by_cases hn : q = 0
      · simp [hn]
      rw [hq,natDegree_mul (cyclotomic_ne_zero p ℚ) hn] at deg
      omega
    have heq : P = cyclotomic p ℚ * C (q.coeff 0) :=
      hq.trans (congrArg (cyclotomic p ℚ * ·) (eq_C_of_natDegree_eq_zero h0))
    have coeff (a : Fin p) : (m a : ℚ) = q.coeff 0 := by
      have e := congrArg (fun R : ℚ[X] => R.coeff a.val) heq
      simpa [P,finsetSum_coeff,coeff_C_mul,coeff_mul_C,coeff_X_pow,cyclotomic_prime,
        ← Fin.ext_iff, mul_ite, a.isLt] using e
    exact fun a b => Nat.cast_injective (R := ℚ) ((coeff a).trans (coeff b).symm)
  · intro h
    have hu : ∀ i, m i = m ⟨0,hp'.pos⟩ := fun i => h _ _
    simp only [hu,← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) p,hζ.geom_sum_eq_zero hp'.one_lt,mul_zero]

variable {S : Type} [Fintype S]

def count (t : S → Fin p) (m : S → ℕ) (a : Fin p) :=
  ∑ x ∈ Finset.univ.filter (fun x => t x = a), m x

omit [Fact p.Prime] in
theorem group_fibres (t : S → Fin p) (m : S → ℕ) :
    (∑ x : S, (m x : ℂ) * ζ ^ (t x : ℕ)) =
      ∑ a : Fin p, (count t m a : ℂ) * ζ ^ (a : ℕ) := by
  simp only [count,Nat.cast_sum,Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin p))]
  simp

theorem fibre_cancel (hζ : IsPrimitiveRoot ζ p) (t : S → Fin p) (m : S → ℕ) :
    (∑ x : S, (m x : ℂ) * ζ ^ (t x : ℕ)) = 0 ↔ ∀ a b, count t m a = count t m b := by
  rw [group_fibres,cancel_iff hζ]

variable {I G C : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
  {Z : I → G → ℂ} {X : C → Block d} {B : G → Block d} {insert : C → G → G}

theorem surviving_type (hζ : IsPrimitiveRoot ζ p) (t : S → Fin p) (m : I → S → ℕ)
    (h : Separates Z X B insert) (i : I) (hne : ∃ a b, count t (m i) a ≠ count t (m i) b) :
    ∃ n ≤ ∑ j, d j ^ 2, ∃ (a : Fin n → C) (w : Fin n → ℂ),
      ∀ g, Z i g = ∑ k, w k * (∑ x : S, ζ ^ (t x : ℕ) *
        ∑ j, (m j x : ℂ) * Z j (insert (a k) g)) := by
  let c := fun j => ∑ x : S, (m j x : ℂ) * ζ ^ (t x : ℕ)
  have hc : c i ≠ 0 := by
    obtain ⟨a,b,ne⟩ := hne
    exact fun he => ne ((fibre_cancel hζ t (m i)).mp he a b)
  obtain ⟨n,b,a,w,eq⟩ := h.decode c i hc
  refine ⟨n,b,a,w,fun g => ?_⟩
  rw [eq]
  refine Finset.sum_congr rfl fun k _ => congrArg (w k * ·) ?_
  simp only [observable,c,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,mul_left_comm]

end Holant.Framework.Separation
