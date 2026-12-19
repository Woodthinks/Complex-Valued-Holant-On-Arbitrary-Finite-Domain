import Holant.SixRelations
import Holant.SixSaturation

/-! The bound is uniform in the continuous eigenvalue data. Only
the number of eigenlines enters the list of integral equations. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {I J A B : Type}

def Bound (I : Type) (n : ℕ) : Prop :=
  ∀ (E : Equations I) (x : I → ℝ) (v : E → ℤ), matrix E ℝ x = (fun e => (v e : ℝ)) →
    n • v ∈ LinearMap.range (matrix E ℤ)

theorem Bound.dvd {m n : ℕ} (hm : Bound I m) (h : m ∣ n) : Bound I n := by
  intro E x v he
  obtain ⟨k,rfl⟩ := h
  rw [mul_comm,mul_smul]
  exact Submodule.smul_of_tower_mem _ k (hm E x v he)

theorem bound (I : Type) [Fintype I] : ∃ n : ℕ,0 < n ∧ Bound I n := by
  have h (E : Equations I) := common_power (LinearMap.range (matrix E ℤ))
  choose n hn he using h
  refine ⟨∏ E,n E,prod_pos (fun i _ => hn _),fun E x v hx => ?_⟩
  obtain ⟨m,hm⟩ := dvd_prod_of_mem n (mem_univ E)
  rw [hm,mul_comm,mul_smul]
  exact Submodule.smul_of_tower_mem _ m (he E v (integral_sol E hx))

theorem uniform_bound (d : ℕ) :
    ∃ n : ℕ,0 < n ∧ ∀ j ≤ d, Bound (Fin j) n := by
  choose n hn he using fun i : Fin (d+1) => bound (Fin i.val)
  refine ⟨∏ i,n i,prod_pos (fun i _ => hn _),fun j hj => ?_⟩
  exact (he ⟨j,Nat.lt_succ_of_le hj⟩).dvd (dvd_prod_of_mem n (mem_univ _))

theorem Bound.remove {n : ℕ} (hb : Bound I n)
    (E : Equations I) (x : I → ℝ) (v : E → ℤ)
    (h : matrix E ℝ x = (fun e => (v e : ℝ))) :
    ∃ z : I → ℤ, matrix E ℝ (n • x - (fun i => (z i : ℝ))) = 0 := by
  obtain ⟨z,hz⟩ := hb E x v h
  refine ⟨z,?_⟩
  have he := matrix_comp E (Int.castAddHom ℝ) z
  rw [hz] at he
  rw [map_sub,map_nsmul,h]
  apply sub_eq_zero.mpr
  exact (show n • (fun e => (v e : ℝ)) = (Int.castAddHom ℝ) ∘ (n • v) by
    funext e; simp).trans he.symm

end Holant.Six
