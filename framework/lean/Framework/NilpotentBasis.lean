import Framework.JordanExtension

/-! Jordan bases for nilpotent endomorphisms, constructed by induction on a nilpotence bound through the range. No Jordan form result is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1040000
noncomputable section
namespace Holant.Framework.Sliding
open Module
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (T : Module.End ℂ M)
variable [FiniteDimensional ℂ M]

def trivialChains (D : Type) : Chains D where
  a := fun _ => 0
  w := fun _ => 0
  up := id
  down := id
  bounded _ := le_rfl
  step _ h := (lt_irrefl _ h).elim
  before _ h := (lt_irrefl _ h).elim

theorem adapted_of_power (n : ℕ) (h : T^(n+1)=0) : Adapted T := by
  induction n generalizing M with
  | zero =>
    rw [pow_one] at h
    refine ⟨_,trivialChains _,finBasis ℂ M,?_⟩
    intro x
    simp [trivialChains,h]
  | succ n ih =>
    apply grow_basis
    exact ih _ (image_vanish T (n+1) h)

theorem jordan (z : IsNilpotent T) : Adapted T := by
  obtain ⟨n,h⟩ := z
  exact adapted_of_power T n (by rw [pow_succ,h,zero_mul])

theorem basis (z : IsNilpotent T) :
    ∃ (D : Type) (_ : Fintype D) (J : Chains D) (b : Basis D ℂ M), Aligned T J b := by
  obtain ⟨D,J,b,c⟩ := jordan T z
  exact ⟨D,FiniteDimensional.fintypeBasisIndex b,J,b,c⟩

end Holant.Framework.Sliding
