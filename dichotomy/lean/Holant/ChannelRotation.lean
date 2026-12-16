import Holant.ChannelSelection

/-!
# Diagonal coordinates for infinitesimal operations

Products of eigenvalues on synchronized copies correspond to sums of
the entries of an infinitesimal direction. The conversion in each direction
takes place by finite interpolation, allowing arbitrary linear relations
among the infinitesimal entries.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

open Gauge Corners
variable [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem mixed_diagonal {n : ℕ} (p : Fin n → X → ℂ) :
    mixed (fun i => diagonal (p i)) = diagonal (fun x => ∏ i, p i (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y; simp [mixed]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [Matrix.diagonal_apply_ne _ h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

omit [Fintype X] [DecidableEq X] in
theorem tensor_star (n : ℕ) (A : Op X) : (tensor n A)ᴴ = tensor n Aᴴ :=
  mixed_star (fun _ => A)

theorem unitary_right (U : Rot X) : U.val * U.valᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

def tensorRotation (n : ℕ) (U : Rot X) : Rot (Fin n → X) :=
  ⟨tensor n U.val,Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose,tensor_star,← tensor_mul,unitary_right,tensor_one])⟩

theorem rotate_tensor (U : Rot X) (p : X → ℂ) (n : ℕ) :
    tensor n (rotateDiagonal U p) =
      rotateDiagonal (tensorRotation n U) (fun x => ∏ i, p (x i)) := by
  have hd : tensor n (diagonal p) = diagonal (fun x => ∏ i, p (x i)) :=
    mixed_diagonal (fun _ => p)
  simp only [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    tensorRotation,tensor_mul,tensor_star,hd]

theorem rotate_slot (U : Rot X) (p : X → ℂ) {n : ℕ} (i : Fin n) :
    slot i (rotateDiagonal U p) = rotateDiagonal (tensorRotation n U) (fun x => p (x i)) := by
  let u : Fin n → Op X := fun _ => U.val
  let d : Fin n → X → ℂ := fun j => if j = i then p else 1
  have he : slot i (rotateDiagonal U p) =
      mixed u * mixed (fun j => diagonal (d j)) * mixed (fun j => (u j)ᴴ) := by
    rw [slot,mixed_mul,mixed_mul]
    apply congrArg mixed
    funext j
    by_cases hj : j = i
    · simp [hj,d,u,rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
    · simp [hj,d,u,unitary_right U]
  have hd : (fun x : Fin n → X => ∏ j, d j (x j)) = fun x => p (x i) := by
    funext x
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [d]
    · intro j _ hj
      simp [d,hj]
  rw [he,mixed_diagonal,hd,← mixed_star,rotateDiagonal,Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  rfl

theorem rotate_insertion (U : Rot X) (p : X → ℂ) (n : ℕ) :
    insertion n (rotateDiagonal U p) =
      rotateDiagonal (tensorRotation n U) (fun x => ∑ i, p (x i)) := by
  simp only [insertion_def,rotate_slot]
  simp only [rotateDiagonal,← map_sum]
  congr 1
  ext x y
  by_cases h : x = y
  · subst y; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply,h]

variable {S : Set (Op X)} (h1 : (1 : Op X) ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)

include h1 in
omit [Fintype X] in
theorem copies_one (n : ℕ) : (1 : Op (Fin n → X)) ∈ copies S n := by
  rw [← tensor_one]
  exact copy_mem h1 n

include h1 hm in
theorem tangent_from_diagonal {U : Rot X} {p q : X → ℂ}
    (hp : tab (rotateDiagonal U p) ∈ cone (tab '' S))
    (he : ∀ (n : ℕ) (x y : Fin n → X), (∏ i, p (x i)) = (∏ i, p (y i)) →
      (∑ i, q (x i)) = ∑ i, q (y i)) :
    rotateDiagonal U q ∈ tangent S := by
  intro n
  have hv := cone_iff_copies.mp hp n
  rw [rotate_tensor] at hv
  rw [rotate_insertion]
  exact spectral_substitution (copies_multiplicative hm n) hv (he n) (.inr (copies_one h1 n))

include h1 hm in
theorem diagonal_from_tangent {U : Rot X} {p q : X → ℂ}
    (hp : rotateDiagonal U p ∈ tangent S)
    (he : ∀ (n : ℕ) (x y : Fin n → X), (∑ i, p (x i)) = (∑ i, p (y i)) →
      (∏ i, q (x i)) = ∏ i, q (y i)) :
    tab (rotateDiagonal U q) ∈ cone (tab '' S) := by
  apply cone_iff_copies.mpr
  intro n
  have hv := (tangent_iff.mp hp) n
  rw [rotate_insertion] at hv
  rw [rotate_tensor]
  exact spectral_substitution (copies_multiplicative hm n) hv (he n) (.inr (copies_one h1 n))

end Holant.Channel.Mixing