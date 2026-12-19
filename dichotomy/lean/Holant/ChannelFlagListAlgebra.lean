import Holant.ChannelFlagScanTest
import Holant.DescentRational
import Holant.ChannelFlagScanAt
import Holant.ClassicalMassList

/-!
# Algebraicity of the finite spectral lists
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Channel.Filtration.Spectra
open Finset Pauli
open scoped Classical

def Algebraic (L : Set ℂ) : Prop := ∀ z ∈ L, IsAlgebraic ℚ z
namespace Algebraic
variable {L H : Set ℂ}

theorem union (h : Algebraic L) (k : Algebraic H) : Algebraic (L ∪ H) :=
  fun z hz => hz.elim (h z) (k z)

theorem zero (h : Algebraic L) : Algebraic (insert 0 L) := by
  rintro z (rfl | hz)
  · exact isAlgebraic_zero
  exact h z hz

theorem mul (h : Algebraic L) (k : Algebraic H) : Algebraic (Set.image2 (· * ·) L H) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (h x hx).mul (k y hy)

theorem div (h : Algebraic L) (k : Algebraic H) : Algebraic (Set.image2 (· / ·) L H) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change IsAlgebraic ℚ (x / y)
  rw [div_eq_mul_inv]
  exact (h x hx).mul (k y hy).inv

theorem inv (h : Algebraic L) : Algebraic ((fun z => z⁻¹) '' L) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (h x hx).inv

theorem sq (h : Algebraic L) : Algebraic ((fun z : ℂ => z ^ 2) '' L) := by
  rintro _ ⟨x,hx,rfl⟩
  change IsAlgebraic ℚ (x ^ 2)
  rw [_root_.sq]
  exact (h x hx).mul (h x hx)

theorem sums (h : Algebraic L) (n : ℕ) : Algebraic (sums n L) := by
  intro z hz
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
  obtain ⟨_,f,rfl⟩ := Set.mem_iUnion.mp ha
  exact sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
    (fun i _ => h _ (f i).property)

theorem ranks (n : ℕ) : Algebraic (ranks n) := by
  rintro _ ⟨a,_,rfl⟩
  exact isAlgebraic_natCast _

theorem multipliers (h : Algebraic L) (n : ℕ) : Algebraic (multipliers n L) :=
  (h.zero.sums n).inv

theorem mixtures (h : Algebraic L) (n : ℕ) : Algebraic (mixtures n L) :=
  ((ranks n).mul h.zero).sums n

theorem spectator (h : Algebraic L) (n : ℕ) : Algebraic (spectator n L) :=
  (h.sums n).div ((h.sums n).sums n)

theorem grow (h : Algebraic L) (n : ℕ) : Algebraic (grow n L) :=
  (h.union ((h.sums n).mul (h.spectator n))).union ((h.spectator n).sq.sums n)

theorem tests (h : Algebraic L) (n : ℕ) : Algebraic (tests n L) := by
  have a := h.mixtures n
  have b := a.multipliers n
  exact b.union ((b.mul (a.union h).zero).grow n)

theorem cross (h : Algebraic L) (k : Algebraic H) (n : ℕ) : Algebraic (Mass.cross n L H) :=
  ((h.mul k).mul (h.multipliers n)).zero

theorem chain (h : Algebraic L) (n m : ℕ) : Algebraic (Mass.chain n L m) := by
  induction m with
  | zero => exact h.zero.sums n
  | succ m ih => exact ih.union (((ranks n).mul ih).cross ((ranks n).mul (h.zero.sums n)) n)

theorem singles (h : Algebraic L) (n : ℕ) : Algebraic (Mass.singles n L) :=
  ((h.chain n n).mul (h.multipliers n)).mul h.zero

end Algebraic
end Holant.Channel.Filtration.Spectra
/-!
# A uniform good-prime bound

Above the largest absolute value of a polynomial's nonzero integer
coefficients, every such coefficient is a unit. A tie between two
monomials then forces every nonzero root to be a unit too.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Holant.Channel.Filtration.Spectra
open Finset Descent Polynomial
open scoped Classical

theorem good_int {n : ℤ} (hn : n ≠ 0) {k : Type} [Field k] (v : Place k)
    (hp : n.natAbs < ringChar k) : v.A.valuation (n : ℂ) = 1 := by
  have he : v.reduce (n : v.A) ≠ 0 := by
    rw [map_intCast,Ne,CharP.intCast_eq_zero_iff k (ringChar k)]
    intro h
    have ht : ringChar k ∣ n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ht)
  simpa using (v.unit_iff _).mp he

theorem good_root {z : ℂ} (h : IsAlgebraic ℚ z) (hn : z ≠ 0) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (v : Place k), N < ringChar k →
      ReplayOp.Good v z := by
  obtain ⟨P,hP,he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h
  let s := range (P.natDegree + 1)
  refine ⟨∑ i ∈ s, (P.coeff i).natAbs,fun k _ v hp => ?_⟩
  rw [aeval_eq_sum_range] at he
  simp only [zsmul_eq_mul] at he
  have ht : ∃ i ∈ s, (P.coeff i : ℂ) * z^i ≠ 0 :=
    ⟨P.natDegree,mem_range.mpr (Nat.lt_succ_self _),
      mul_ne_zero (Int.cast_ne_zero.mpr (mt leadingCoeff_eq_zero.mp hP)) (pow_ne_zero _ hn)⟩
  obtain ⟨i,hi,j,hj,hij,h₁,h₂,et⟩ := v.tie _ _ he ht
  have hu (i) (hi : i ∈ s) (hc : (P.coeff i : ℂ) * z^i ≠ 0) :
      v.A.valuation ((P.coeff i : ℂ) * z^i) = v.A.valuation z ^ i := by
    rw [map_mul,good_int (Int.cast_ne_zero.mp (left_ne_zero_of_mul hc)) v
      ((single_le_sum (f := fun i => (P.coeff i).natAbs)
        (fun _ _ => Nat.zero_le _) hi).trans_lt hp),one_mul,map_pow]
  rw [hu i hi h₁,hu j hj h₂] at et
  have hv : v.A.valuation z ≠ 0 := (_root_.map_ne_zero _).mpr hn
  by_contra h
  exact hij (pow_right_injective₀ (pos_of_ne_zero hv) h et)

theorem Algebraic.good {L : Set ℂ} (h : Algebraic L) (hl : L.Finite) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (v : Place k), N < ringChar k →
      Good (ReplayOp.Good v) L := by
  let S := L \ {0}
  let _ : Fintype S := (show S.Finite from hl.sdiff).fintype
  choose n hn using fun z : S => good_root (h _ z.property.1) z.property.2
  refine ⟨∑ z, n z,fun k _ v hp z hz h₀ => ?_⟩
  let a : S := ⟨z,hz,h₀⟩
  exact hn a k v ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
    (mem_univ _)).trans_lt hp)

end Holant.Channel.Filtration.Spectra
