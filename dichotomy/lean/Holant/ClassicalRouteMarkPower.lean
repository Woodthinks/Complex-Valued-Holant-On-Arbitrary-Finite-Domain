import Holant.ClassicalRouteToralReturn

/-! The action on the finite weight marks can be removed by a single
factorial power. A projected pure return with this mark permutation
therefore lies in the centralizer used by the toral power theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel Gauge Corners Mixing
open scoped Classical

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]

omit [Fintype D] in
theorem maps_marks_pow (label : X → D) (σ : Equiv.Perm D) (M : Op X)
    (h : ∀ x y, M x y ≠ 0 → label x = σ (label y)) (n : ℕ) :
    ∀ x y, (M ^ n) x y ≠ 0 → label x = (σ ^ n) (label y) := by
  induction n with
  | zero =>
    intro x y hn
    rw [pow_zero,Matrix.one_apply] at hn
    obtain rfl : x = y := by simpa using hn
    rw [pow_zero]
    rfl
  | succ n ih =>
    intro x y hn
    rw [pow_succ',Matrix.mul_apply] at hn
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [pow_succ',Equiv.Perm.mul_apply,← ih z y (right_ne_zero_of_mul hz)]
    exact h x z (left_ne_zero_of_mul hz)

theorem mark_power_commutes (label : X → D) (σ : Equiv.Perm D) (M : Op X)
    (h : ∀ x y, M x y ≠ 0 → label x = σ (label y)) (u : D → ℂ) :
    Commute (M ^ (Fintype.card D).factorial) (Matrix.diagonal (u ∘ label)) := by
  have hp : σ ^ (Fintype.card D).factorial = 1 := by
    classical
    rw [← Fintype.card_perm]
    exact pow_card_eq_one
  change (M ^ (Fintype.card D).factorial) * Matrix.diagonal (u ∘ label) =
    Matrix.diagonal (u ∘ label) * (M ^ (Fintype.card D).factorial)
  ext x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases e : (M ^ (Fintype.card D).factorial) x y = 0
  · simp [e]
  have hc := maps_marks_pow label σ M h _ x y e
  rw [hp,Equiv.Perm.one_apply] at hc
  simp only [Function.comp_apply,hc,mul_comm]

theorem in_frame_mark_power (Q : Rot X) (label : X → D) (σ : Equiv.Perm D) (M : Op X)
    (h : ∀ x y, (Q.valᴴ * M * Q.val) x y ≠ 0 → label x = σ (label y))
    (u : D → ℝ) :
    Commute (M ^ (Fintype.card D).factorial) (realRotate Q (u ∘ label)) := by
  let g := (Unitary.conjStarAlgAut ℂ (Op X) Q).toRingEquiv
  let e := g.symm
  have hM : e M = Q.valᴴ * M * Q.val := by
    apply g.injective
    rw [g.apply_symm_apply M]
    change M = (Unitary.conjStarAlgAut ℂ (Op X) Q) (Q.valᴴ * M * Q.val)
    simp only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]
    rw [rot_right,Matrix.mul_one,← Matrix.mul_assoc Q.val Q.valᴴ M,rot_right,Matrix.one_mul]
  have he : e (realRotate Q (u ∘ label)) = Matrix.diagonal (Complex.ofReal ∘ u ∘ label) := by
    change g.symm (g (Matrix.diagonal (Complex.ofReal ∘ u ∘ label))) = _
    exact g.symm_apply_apply _
  change (M ^ (Fintype.card D).factorial) * realRotate Q (u ∘ label) =
    realRotate Q (u ∘ label) * (M ^ (Fintype.card D).factorial)
  apply e.injective
  rw [map_mul,map_mul,map_pow,hM,he]
  exact (mark_power_commutes label σ (Q.valᴴ * M * Q.val) h (Complex.ofReal ∘ u)).eq

end Holant.Pauli.Route
