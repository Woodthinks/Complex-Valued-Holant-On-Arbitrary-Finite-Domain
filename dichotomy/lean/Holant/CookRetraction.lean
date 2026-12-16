import Holant.CookDouble

/-!
# Rectangular transfer through an arbitrary permutation

For a retraction j*i=1, contraction with i on incoming positions and
j on outgoing positions preserves the partition sum. The domain of
positions can be any finite type. This includes self-wires and the
empty circuit.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Transfer
open scoped Classical

variable {X Y K : Type} [Fintype K]

def kernel (i : Matrix Y X ℂ) (y : K → Y) (x : K → X) :=
  ∏ k, i (y k) (x k)

theorem move (i : Matrix Y X ℂ) (π : Equiv.Perm K) (y : K → Y) (x : K → X) :
    kernel i y (x ∘ π) = kernel i (y ∘ π.symm) x := by
  unfold kernel
  rw [← Equiv.prod_comp π (fun k => i ((y ∘ π.symm) k) (x k))]
  simp

variable [Fintype Y] [DecidableEq K] [DecidableEq X]
variable (i : Matrix Y X ℂ) (j : Matrix X Y ℂ)

theorem cancellation (e : j * i = 1) (x z : K → X) :
    (∑ y : K → Y, kernel j z y * kernel i y x) = if z = x then 1 else 0 := by
  have h : (∑ y : K → Y, kernel j z y * kernel i y x) =
      ∏ k, (j * i) (z k) (x k) := by
    simp only [kernel,← Finset.prod_mul_distrib,Matrix.mul_apply,Fintype.prod_sum]
  rw [h,e]
  split
  · subst z
    simp
  rename_i ne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

theorem contract (e : j * i = 1) (π : Equiv.Perm K) (x z : K → X) :
    (∑ y : K → Y, kernel j z (y ∘ π) * kernel i y x) =
      if z = x ∘ π then 1 else 0 := by
  have u : z ∘ π.symm = x ↔ z = x ∘ π := by
    constructor
    · intro h
      rw [← h]
      funext k
      simp
    · rintro rfl
      funext k
      simp
  simp only [move,cancellation i j e,u]

variable [Fintype X]

def lift (T : (K → X) → (K → X) → ℂ) (x z : K → Y) :=
  ∑ a : K → X, ∑ b : K → X, kernel i x a * T a b * kernel j b z

theorem closed (e : j * i = 1) (π : Equiv.Perm K)
    (T : (K → X) → (K → X) → ℂ) :
    (∑ y : K → Y, lift i j T y (y ∘ π)) = ∑ x : K → X, T x (x ∘ π) := by
  unfold lift
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  calc
    _ = ∑ z : K → X, T x z * (∑ y : K → Y, kernel j z (y ∘ π) * kernel i y x) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ac_rfl
    _ = T x (x ∘ π) := by simp [contract i j e π]

end Holant.Cook.Transfer
