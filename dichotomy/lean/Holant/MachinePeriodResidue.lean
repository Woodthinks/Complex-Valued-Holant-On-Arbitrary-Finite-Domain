import Holant.MachinePeriodClosed
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Simultaneous specialization along unbounded indices

Take any maximal ideal containing the sequences of finite support.
Finitely many zero identities in the residue field then hold together
at arbitrarily large components, since the product of their zero
indicators has residue one.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Period
variable {Ω : ℕ → Type} [∀ i, Field (Ω i)]

def eventuallyZero (Ω : ℕ → Type) [∀ i, Field (Ω i)] : Ideal (∀ i, Ω i) where
  carrier := {f | ∃ m : ℕ, ∀ i ≥ m, f i = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨m,h⟩ ⟨n,k⟩
    refine ⟨max m n,fun i hi => ?_⟩
    rw [Pi.add_apply,h i (le_trans (le_max_left _ _) hi),
      k i (le_trans (le_max_right _ _) hi),add_zero]
  smul_mem' := by
    rintro f g ⟨m,h⟩
    exact ⟨m,fun i hi => by rw [smul_eq_mul,Pi.mul_apply,h i hi,mul_zero]⟩

theorem proper : eventuallyZero Ω ≠ ⊤ := by
  intro he
  have h : 1 ∈ eventuallyZero Ω := he.symm ▸ (Submodule.mem_top :
    (1 : ∀ i, Ω i) ∈ (⊤ : Ideal (∀ i, Ω i)))
  obtain ⟨m,g⟩ := h
  exact one_ne_zero (g m le_rfl)

variable {R J : Type} [Field R] (u : (∀ i, Ω i) →+* R)

theorem selector (f : J → ∀ i, Ω i) (hf : ∀ j, u (f j) = 0) (s : Finset J) :
    ∃ e : (∀ i, Ω i), u e = 1 ∧ ∀ i, e i ≠ 0 → ∀ j ∈ s, f j i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,map_one u,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨e,he,g⟩ := ih
    refine ⟨e * (1 - f j * (f j)⁻¹),by rw [map_mul,map_sub,map_one,map_mul,hf,zero_mul,sub_zero,
      he,one_mul],fun i hi t ht => ?_⟩
    rw [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.mul_apply,Pi.inv_apply] at hi
    rcases Finset.mem_insert.mp ht with rfl|ht
    · by_contra h
      exact hi (by rw [mul_inv_cancel₀ h,sub_self,mul_zero])
    · exact g i (left_ne_zero_of_mul hi) _ ht

theorem simultaneous [Fintype J] (f : J → ∀ i, Ω i) (hf : ∀ j, u (f j) = 0)
    (hu : ∀ x ∈ eventuallyZero Ω, u x = 0) (m : ℕ) :
    ∃ i ≥ m, ∀ j, f j i = 0 := by
  obtain ⟨e,he,g⟩ := selector u f hf Finset.univ
  by_contra h
  have z : e ∈ eventuallyZero Ω := ⟨m,fun i hi => by
    by_contra hne
    exact h ⟨i,hi,fun j => g i hne _ (Finset.mem_univ j)⟩⟩
  exact one_ne_zero (he.symm.trans (hu e z))

end Holant.Oracle.Period
