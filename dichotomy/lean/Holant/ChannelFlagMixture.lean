import Holant.ClassicalBranchRank

/-!
# Disintegration over the labels of the other incidences

Compressing to a selected incidence block kills interference between
distinct tuples. The other incidence choices contribute by ordinary
addition of their unnormalized densities.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Pauli.Conditional Holant.Pauli.Change

open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)}
  (f : Config B → ℂ) (a : Config J) (t : H)

variable [∀ i, Nonempty (B i)]

def matricize := unfoldAt f (Change.Bundle.one B t) (Change.Bundle.view B (Other t)) rfl

omit [∀ t, Fintype (J t)] in
theorem projected_matrix :
    matricize (project E f a) t =
      E t (a t) * matricize f t * (restMap (fun u => E u (a u)) t)ᵀ := by
  let U := fun u => E u (a u)
  ext x y
  have h := congrFun (reshape U f t) (x,y)
  refine h.trans ?_
  unfold matricize
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.kronecker_apply,Function.comp_apply,Matrix.transpose_apply,
    Matrix.mul_apply,Finset.mul_sum,unfoldAt,Matrix.of_apply,readOne,U]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

omit [∀ t, Fintype (J t)] [∀ t, Nonempty (B t)] in
theorem spectator_projection (h : ∀ u, Sectors (E u)) :
    let Q := (restMap (fun u => E u (a u)) t)ᵀ
    Q * Qᴴ = Q := by
  dsimp only
  rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul]
  unfold restMap
  rw [kron_star,kron_mul]
  simp only [fun u => (h u).adj,fun u => (h u).idem]

variable {Y : Type} [Fintype Y] [DecidableEq Y] {V : Matrix (B t) Y ℂ} {j : J t}

omit [∀ t, Fintype (J t)] in
theorem mixed_project (h : ∀ u, Sectors (E u)) (hi : Vᴴ * V = 1)
    (hp : V * Vᴴ = E t j) :
    Vᴴ * reduced (project E f a) (Change.Bundle.one B t) * V =
      Vᴴ * (matricize (project E f a) t * (matricize f t)ᴴ) * V := by
  change Vᴴ * (matricize (project E f a) t * (matricize (project E f a) t)ᴴ) * V = _
  rw [projected_matrix]
  let Q := (restMap (fun u => E u (a u)) t)ᵀ
  have eq : Q * Qᴴ = Q := spectator_projection a t h
  have ev : E t j * V = V := by rw [← hp,Matrix.mul_assoc,hi,Matrix.mul_one]
  by_cases ha : a t = j
  · rw [ha,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(h t).adj]
    simp only [Matrix.mul_assoc,ev]
    rw [← Matrix.mul_assoc Q Qᴴ,eq]
  · have hz : Vᴴ * E t (a t) = 0 := by
      rw [← ev,Matrix.conjTranspose_mul,(h t).adj,Matrix.mul_assoc,
        (h t).orth _ _ (Ne.symm ha),Matrix.mul_zero]
    simp only [← Matrix.mul_assoc,hz,Matrix.zero_mul]

variable [∀ i, DecidableEq (B i)]

theorem mixture (h : ∀ u, Sectors (E u)) (hi : Vᴴ * V = 1)
    (hp : V * Vᴴ = E t j)
    (hs : ∀ u, (∑ k, E u k) * reduced f (Change.Bundle.one B u) =
      reduced f (Change.Bundle.one B u)) :
    Vᴴ * reduced f (Change.Bundle.one B t) * V =
      ∑ a, Vᴴ * reduced (project E f a) (Change.Bundle.one B t) * V := by
  have hm : ∑ a, matricize (project E f a) t = matricize f t := by
    ext x y
    rw [Matrix.sum_apply]
    have he := congrFun (superpose E hs) ((readOne B t).symm (x,y))
    rw [Finset.sum_apply] at he
    exact he
  simp only [mixed_project f _ t h hi hp,← Matrix.sum_mul,← Matrix.mul_sum,hm]
  rfl

end Positive
end Holant.Channel.Filtration