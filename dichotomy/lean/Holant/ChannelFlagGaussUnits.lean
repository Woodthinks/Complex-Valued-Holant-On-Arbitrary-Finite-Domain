import Holant.ChannelFlagGaussPlace

/-! A fixed transcendence basis allows any fixed finite complex menu to be reduced faithfully. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Descent.Place
open Finset
open scoped Classical
variable {ι k : Type} {x : ι → ℂ} [Field k] {v : Place k} {p : ℕ}

open MvPolynomial

/-- The chosen residue variables remain algebraically independent in characteristic p. -/
def Gauss (v : Place k) (p : ℕ) (x : ι → ℂ) : Prop :=
  ∃ b : MvPolynomial ι ℤ →+* v.A,
    (∀ P,v.reduce (b P) = 0 → MvPolynomial.C (p:ℤ) ∣ P) ∧
    (∀ P,(b P : ℂ) = MvPolynomial.aeval x P)

def Avoids (v : Place k) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, z ≠ 0 → v.A.valuation z = 1

theorem Gauss.rational (hg : v.Gauss p x) (hp : p.Prime)
    (hx : IsTranscendenceBasis ℤ x) : v.Rational p := by
  obtain ⟨b,hb,he⟩ := hg
  exact v.rational_gauss hp hx b hb he

theorem coefficient_limit (hx : IsTranscendenceBasis ℤ x)
    (a : Algebra.adjoin ℤ (Set.range x)) :
    ∃ n : ℕ,∀ {k : Type} [Field k] (v : Place k) {p : ℕ},v.Gauss p x →
      n < p → (a : ℂ) ≠ 0 → v.A.valuation a = 1 := by
  by_cases ha : (a : ℂ) = 0
  · refine ⟨0,?_⟩
    intro k _ v p hg hn hn'
    exact (hn' ha).elim
  let P := hx.1.repr a
  have h : MvPolynomial.aeval x P = (a : ℂ) := hx.1.aeval_repr a
  obtain ⟨m,hm⟩ : ∃ m,P.coeff m ≠ 0 := by
    by_contra! e
    have : P = 0 := MvPolynomial.ext _ _ fun i => by simpa using e i
    exact ha (by rw [← h,this,map_zero])
  refine ⟨(P.coeff m).natAbs,?_⟩
  intro k _ v p hg hn _
  obtain ⟨b,hb,he⟩ := hg
  rw [← h,← he]
  apply (v.unit_iff _).mp
  intro hz
  have hd := Int.natAbs_le_of_dvd_ne_zero
    ((C_dvd_iff_dvd_coeff _ P).mp (hb P hz) m) hm
  rw [Int.natAbs_natCast] at hd
  exact hn.not_ge hd

theorem unit_tie {z a b : ℂ} (hz : z ≠ 0) (ha : v.A.valuation a = 1)
    (hb : v.A.valuation b = 1) {i j : ℕ} (hij : i < j)
    (he : v.A.valuation (a * z ^ i) = v.A.valuation (b * z ^ j)) :
    v.A.valuation z = 1 := by
  let n := j - i
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt hij
  have hj : j = i + n := by unfold n; omega
  rw [map_mul,map_mul,ha,hb,one_mul,one_mul,hj,pow_add,map_mul] at he
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  rw [one_pow,← map_pow]
  exact mul_left_cancel₀ ((map_ne_zero v.A.valuation).mpr (pow_ne_zero i hz))
    (he.symm.trans (mul_one _).symm)

end Holant.Descent.Place
