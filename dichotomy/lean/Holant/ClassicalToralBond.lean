import Holant.ClassicalToralLocal

/-!
# Rotation of a factored pair

The coefficient matrix undergoes left multiplication and transposed
right multiplication. The complementary ket is transformed on the
remaining positions by the same product change of coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli
namespace Change.Paired

open Matrix Channel Gauge Bundle
open scoped MatrixOrder ComplexOrder Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} {i j : I} (Q : Paired f i j)

abbrev Other (i j : I) := ({i,j}ᶜ : Finset I)

def transformed (U : ∀ k, Op (D k)) := U i * Q.W * (U j)ᵀ

def spectator (U : ∀ k, Op (D k)) : Slice D (Other i j) → ℂ :=
  kron (X := fun t : Other i j => D t) (Y := fun t : Other i j => D t)
    (fun t => U t) *ᵥ Q.v

theorem change_pair (U : ∀ k, Op (D k)) (a : Config D) :
    (kron U *ᵥ f) a = Q.transformed U (a i) (a j) *
      Q.spectator U ((view D (Other i j)).read a) := by
  let e := ((one D j).add i (by simp [Q.distinct])).split (view D (Other i j)) rfl
  let m := fun p : D i × D j => U i (a i) p.1 * Q.W p.1 p.2 * U j (a j) p.2
  let n := fun z : Slice D (Other i j) => (∏ t : Other i j, U t (a t) (z t)) * Q.v z
  have h₁ : Q.transformed U (a i) (a j) = ∑ p, m p := by
    simp only [transformed, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Fintype.sum_prod_type, m]
    rw [Finset.sum_comm]
  rw [h₁]
  change _ = (∑ p, m p) * ∑ z, n z
  have hm : (∑ p, m p) * ∑ z, n z = ∑ x : (D i × D j) × Slice D (Other i j), m x.1 * n x.2 := by
    rw [Fintype.sum_prod_type (f := fun x : (D i × D j) × Slice D (Other i j) => m x.1 * n x.2)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hm]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  let b := fun k => U k (a k) (x k)
  change (∏ k, b k) * f x = (b i * Q.W (x i) (x j) * b j) *
    ((∏ k : Other i j, b k) * Q.v ((view D (Other i j)).read x))
  rw [Q.value, Finset.prod_coe_sort, ← Finset.prod_mul_prod_compl {i,j} b,
    Finset.prod_insert (show i ∉ ({j} : Finset I) by simp [Q.distinct]),
    Finset.prod_singleton]
  unfold Other
  ring

end Change.Paired

end Holant.Pauli

