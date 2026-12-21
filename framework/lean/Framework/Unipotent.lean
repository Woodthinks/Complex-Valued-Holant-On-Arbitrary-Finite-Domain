import Framework.Leading
import Framework.Nilpotent
import Holant.WordMatrix
import Mathlib.Tactic.FieldSimp

/-! The leading-coefficient interpolation branch for unipotent chains. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Unipotent
open Matrix Polynomial Holant.Interpolation
variable {D : Type} [Fintype D] [DecidableEq D] (N : Matrix D D ℂ)

def term (i : D × D) (k : ℕ) : ℂ[X] :=
  C (tab (N^k) i / k.factorial) * descPochhammer ℂ k

def poly (a : ℕ) (i : D × D) : ℂ[X] := ∑ k ∈ Finset.range (a+1), term N i k

theorem term_degree (i : D × D) (k : ℕ) : (term N i k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℂ k).le

theorem degree (a : ℕ) (i : D × D) : (poly N a i).natDegree ≤ a :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (term_degree N i k).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem top (a : ℕ) (i : D × D) :
    (poly N a i).coeff a = tab (N^a) i / a.factorial := by
  change (lcoeff ℂ a) (∑ k ∈ Finset.range (a+1), term N i k) = _
  rw [map_sum,Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (Nat.lt_succ_self a))]
  · have m := (monic_descPochhammer ℂ a).coeff_natDegree
    rw [descPochhammer_natDegree] at m
    rw [lcoeff_apply,term,coeff_C_mul,m,mul_one]
  · intro k hk hn
    rw [lcoeff_apply]
    exact coeff_eq_zero_of_natDegree_lt ((term_degree N i k).trans_lt
      (by have t := Finset.mem_range.mp hk; omega))

theorem value (i : D × D) (k n : ℕ) :
    (term N i k).eval (n:ℂ) = n.choose k • tab (N^k) i := by
  rw [term,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,nsmul_eq_mul]
  have e : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

theorem power_expansion {a : ℕ} (z : N^(a+1) = 0) (n : ℕ) :
    (N+1)^n = ∑ k ∈ Finset.range (a+1), n.choose k • N^k := by
  rw [(Commute.one_right N).add_pow n]
  simp only [one_pow,mul_one,← nsmul_eq_mul']
  rcases le_total n a with h|h
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro k _ hk
    have e : n < k := by simp at hk; omega
    rw [Nat.choose_eq_zero_of_lt e,zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro k _ hk
    have e : a+1 ≤ k := by simpa using hk
    rw [pow_eq_zero_of_le e z,smul_zero]

theorem evaluate {a : ℕ} (z : N^(a+1) = 0) (i : D × D) (n : ℕ) :
    (poly N a i).eval (n:ℂ) = tab ((N+1)^n) i := by
  rw [poly,eval_finsetSum,power_expansion N z]
  simp only [value,tab,Matrix.sum_apply,Matrix.smul_apply]

theorem extract {a : ℕ} (z : N^(a+1) = 0) :
    tab (N^a) ∈ cone (Set.range fun k : ℕ => tab ((N+1)^k)) := by
  have hz : (a.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have e : tab (N^a) = (a.factorial:ℂ) • (fun i => (poly N a i).coeff a) := by
    funext i
    rw [Pi.smul_apply,top,smul_eq_mul,mul_div_cancel₀ _ hz]
  rw [e]
  apply cone_smul
  apply mem_cone_of_powers
  intro r
  obtain ⟨c,eq⟩ := Interpolate.leading_power (poly N a) (degree N a) r
  rw [eq]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_,Set.mem_range_self j.val,
    congrArg (power r) (funext (fun i => (evaluate N z i j.val).symm))⟩

end Holant.Framework.Unipotent
