import Holant.ScalarUniformMenus

/-! Finite menus for squared norms of bounded local book rows. They
allow the common place to preserve a nonzero normalization scalar. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open scoped Classical

def boundedNormMenu (S : Finset ℂ) (N : ℕ) : Finset ℂ :=
  (Finset.range (N + 1)).biUnion fun n =>
    (Finset.univ : Finset (Fin n → {z : ℂ // z ∈ S})).image
      (fun a => ∑ i,star (a i).val * (a i).val)

theorem boundedNormMenu_mem {X : Type} [Fintype X] (S : Finset ℂ) (N : ℕ)
    (f : X → ℂ) (listed : ∀ x,f x ∈ S) (size : Fintype.card X ≤ N) :
    (∑ x,star (f x) * f x) ∈ boundedNormMenu S N := by
  let e := Fintype.equivFin X
  let a : Fin (Fintype.card X) → {z : ℂ // z ∈ S} := fun i => ⟨f (e.symm i),listed _⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨Fintype.card X,Finset.mem_range.mpr (Nat.lt_succ_of_le size),?_⟩
  apply Finset.mem_image.mpr
  refine ⟨a,Finset.mem_univ _,?_⟩
  change (∑ i,star (f (e.symm i)) * f (e.symm i)) = _
  exact e.symm.sum_comp (fun x => star (f x) * f x)

/-- Pairing a product table with a product dual separates into one
finite scalar for each independent factor. -/
theorem product_pairing {I K : Type} [Fintype I] [CommSemiring K]
    {A : I → Type} [∀ i,Fintype (A i)] (f g : ∀ i,A i → K) :
    (∑ x : ∀ i,A i, ∏ i,f i (x i) * g i (x i)) =
      ∏ i,∑ a,f i a * g i a := by
  exact (Fintype.prod_sum fun i a => f i a * g i a).symm

theorem product_pairing_factor_ne_zero {I K : Type} [Fintype I] [Field K]
    {A : I → Type} [∀ i,Fintype (A i)] (f g : ∀ i,A i → K)
    (live : (∑ x : ∀ i,A i, ∏ i,f i (x i) * g i (x i)) ≠ 0) (i : I) :
    (∑ a,f i a * g i a) ≠ 0 := by
  rw [product_pairing] at live
  exact (Finset.prod_ne_zero_iff.mp live) i (Finset.mem_univ i)

end Holant.Oracle.Modular.UniformNormalMenus
