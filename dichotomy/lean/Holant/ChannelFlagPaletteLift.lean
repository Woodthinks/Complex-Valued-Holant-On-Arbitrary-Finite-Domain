import Holant.ChannelFlagUnitPalette
import Holant.ChannelFlagListAlgebra
import Holant.DescentBundle

/-! An integral primal-dual pair from one menu and independent incidence phases. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Descent
open scoped Classical
variable {k : Type} [Field k] {v : Place k} {M : Finset ℂ}

def Admissible (v : Place k) (M : Finset ℂ) := ∀ z ∈ M,z ∈ v.A ∧ star z ∈ v.A

theorem admissible_exists (hm : ∀ z ∈ M,IsAlgebraic ℚ z) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (v : Place k), N < ringChar k → Admissible v M := by
  let S := (M : Set ℂ) ∪ (star '' (M : Set ℂ))
  have hf : S.Finite := M.finite_toSet.union (M.finite_toSet.image _)
  have ha : Spectra.Algebraic S := by
    rintro z (h | ⟨x,hx,rfl⟩)
    · exact hm z h
    exact IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom (hm x hx)
  obtain ⟨N,hN⟩ := ha.good hf
  refine ⟨N,fun k _ v hp z hz => ?_⟩
  have hh (y : ℂ) (hy : y ∈ S) : y ∈ v.A := by
    by_cases h : y = 0
    · exact h.symm ▸ v.A.zero_mem
    exact (v.A.valuation_le_one_iff _).mp (hN k v hp y hy h).le
  exact ⟨hh z (Or.inl hz),hh (star z) (Or.inr ⟨z,hz,rfl⟩)⟩

variable {I D : Type} [Fintype I] [DecidableEq D]
    {p : I → D → D} {f : Data ℂ I D}

theorem UnitPalette.integral (h : UnitPalette v M p f) (hm : Admissible v M) (x : I → D) :
    f x ∈ v.A ∧ star (f x) ∈ v.A := by
  obtain ⟨z,hz,ht⟩ := h.at_row x
  obtain ⟨ha,hb⟩ := hm _ ht
  rw [← v.A.valuation_le_one_iff,map_mul,hz.2,one_mul] at ha
  rw [← v.A.valuation_le_one_iff,star_mul',map_mul,hz.conj,one_mul] at hb
  exact ⟨(v.A.valuation_le_one_iff _).mp ha,(v.A.valuation_le_one_iff _).mp hb⟩

end Holant.Channel.Filtration.Local
