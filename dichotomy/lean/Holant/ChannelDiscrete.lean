import Holant.ChannelApply
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Discretizing a finite array of contrasts

Rational linear functionals approximate the identity on any finite set
of real numbers. After clearing denominators on the array, one integer
weight per entry preserves every additive collision at every degree and
all of the strict contrasts. Powers of two thus give a positive rational
matrix in the required cone.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

open Filter Topology

theorem rational_functionals :
    ∃ L : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun n => (L n x : ℝ)) atTop (𝓝 x) := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose f hmono hbound hf using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  refine ⟨fun n => b.constr ℚ (fun i => f i n),fun x => ?_⟩
  have hx : ∑ i ∈ (b.repr x).support, ((b.repr x i : ℚ) : ℝ) * b i = x := by
    have he := b.linearCombination_repr x
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Rat.smul_def] using he
  simp only [Module.Basis.constr_apply,Finsupp.sum,smul_eq_mul,Rat.cast_sum,Rat.cast_mul]
  conv => rhs; rw [← hx]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hf i)

variable {I : Type} [Fintype I]

theorem rational_positive (v : I → ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 < v i → 0 < f (v i) := by
  obtain ⟨L,hL⟩ := rational_functionals
  have he : ∀ᶠ n in atTop, ∀ i, 0 < v i → 0 < L n (v i) := by
    apply eventually_all.mpr
    intro i
    by_cases h : 0 < v i
    · filter_upwards [(hL (v i)).eventually (lt_mem_nhds h)] with n hn
      exact fun _ => Rat.cast_pos.mp hn
    · exact Eventually.of_forall fun _ hi => (h hi).elim
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨L n,hn⟩

theorem clear_denominators (p : I → ℚ) :
    ∃ d : ℚ, 0 < d ∧ ∀ i, ∃ a : ℤ, d * p i = (a : ℚ) := by
  let D := ∏ i, (p i).den
  have hd : 0 < D := Finset.prod_pos fun i _ => (p i).den_pos
  refine ⟨D,Nat.cast_pos.mpr hd,fun i => ?_⟩
  have hh : (p i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (p j).den) (Finset.mem_univ i)
  obtain ⟨k,hk⟩ := hh
  refine ⟨(k : ℤ) * (p i).num,?_⟩
  rw [hk,Nat.cast_mul,mul_comm ((p i).den : ℚ) (k : ℚ),mul_assoc, Rat.den_mul_eq_num,Int.cast_mul,
    Int.cast_natCast]

theorem separate_array (p : Matrix I I ℝ)
    (hp : ∀ i j, i ≠ j → 0 < p i i + p j j - 2 * p i j) :
    ∃ (L : ℝ →ₗ[ℚ] ℚ) (b : I → I → ℤ),
      (∀ i j, L (p i j) = (b i j : ℚ)) ∧
      ∀ i j, i ≠ j → b i j + b i j < b i i + b j j := by
  let v : I × I → ℝ := fun r => p r.1 r.1 + p r.2 r.2 - 2 * p r.1 r.2
  obtain ⟨f,hf⟩ := rational_positive v
  obtain ⟨d,hd,h⟩ := clear_denominators (fun r : I × I => f (p r.1 r.2))
  choose b hb using h
  let L := d • f
  have ht (i j : I) : L (p i j) = (b (i,j) : ℚ) := hb (i,j)
  refine ⟨L,fun i j => b (i,j),ht,fun i j hij => ?_⟩
  have he : 0 < L (p i i + p j j - 2 * p i j) := mul_pos hd (hf (i,j) (hp _ _ hij))
  rw [two_mul,map_sub,map_add,map_add,ht,ht,ht,sub_pos] at he
  exact_mod_cast he

theorem binary_powers {J : Type} (s : Finset J) (a : J → ℤ) :
    ∏ j ∈ s, (2 : ℝ) ^ a j = (2 : ℝ) ^ (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

def weights (b : I → I → ℤ) : Matrix I I ℝ := Matrix.of fun i j => (2 : ℝ) ^ b i j

omit [Fintype I] in
theorem weights_positive (b : I → I → ℤ) (i j : I) : 0 < weights b i j :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) _

omit [Fintype I] in
theorem weights_rational (b : I → I → ℤ) (i j : I) :
    ∃ q : ℚ, weights b i j = (q : ℝ) :=
  ⟨(2 : ℚ) ^ b i j,by simp [weights]⟩

omit [Fintype I] in
theorem weights_strict {b : I → I → ℤ} (hs : ∀ i j, b i j = b j i)
    (ht : ∀ i j, i ≠ j → b i j + b i j < b i i + b j j) (hn : ∃ i j : I, i ≠ j) :
    StrictClassical (weights b) := by
  obtain ⟨i,j,hij⟩ := hn
  refine ⟨fun u v => (weights_positive b u v).le,fun u v => ?_,fun u => weights_positive b u u,
    fun u v huv => ?_,i,j,hij,weights_positive b i j⟩
  · simp only [weights,Matrix.of_apply,hs u v]
  · simp only [weights,Matrix.of_apply,sq,← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_lt_zpow_right₀ (by norm_num) (ht u v huv)

omit [Fintype I] in
theorem weights_preserve {p : Matrix I I ℝ} {L : ℝ →ₗ[ℚ] ℚ} {b : I → I → ℤ}
    (he : ∀ i j, L (p i j) = (b i j : ℚ)) (n : ℕ) (x y : Fin n → I × I)
    (hv : (∑ k, (p (x k).1 (x k).2 : ℂ)) = ∑ k, (p (y k).1 (y k).2 : ℂ)) :
    (∏ k, (weights b (x k).1 (x k).2 : ℂ)) = ∏ k, (weights b (y k).1 (y k).2 : ℂ) := by
  simp only [← Complex.ofReal_sum,Complex.ofReal_inj] at hv
  have hk := congrArg L hv
  simp only [map_sum,he,← Int.cast_sum,Int.cast_inj] at hk
  simp only [← Complex.ofReal_prod,weights,Matrix.of_apply,binary_powers,hk]

end Holant.Channel.Mixing