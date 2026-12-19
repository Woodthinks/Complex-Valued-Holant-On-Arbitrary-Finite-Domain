import Holant.Coordinates
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A common exponent for the saturation of an integral image. The
ascending chain condition supplies the bound for each equation list. -/
set_option autoImplicit false
namespace Holant.Six
variable {M : Type} [AddCommGroup M] [IsNoetherian ℤ M]

theorem common_power (U : Submodule ℤ M) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : M, (∃ k : ℕ,0 < k ∧ k • x ∈ U) → n • x ∈ U := by
  let F (k : ℕ) : Submodule ℤ M :=
    U.comap (k.factorial • (LinearMap.id : M →ₗ[ℤ] M))
  have mono : Monotone F := by
    intro i j hij x hx
    change j.factorial • x ∈ U
    obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial hij
    rw [ha,mul_comm,mul_smul]
    exact U.smul_of_tower_mem a (show i.factorial • x ∈ U from hx)
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ M) ⟨F,mono⟩
  refine ⟨n.factorial,Nat.factorial_pos _,?_⟩
  rintro x ⟨k,hk,hx⟩
  have he : F n = F (max n k) := hn _ (le_max_left _ _)
  change x ∈ F n
  rw [he]
  change (max n k).factorial • x ∈ U
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hk (le_max_right n k)
  rw [hb,mul_comm,mul_smul]
  exact U.smul_of_tower_mem b hx

end Holant.Six
