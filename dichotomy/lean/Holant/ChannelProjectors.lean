import Holant.ChannelPersistence

/-!
# Spectral projectors in a finite matrix star algebra

Finite interpolation isolates an eigenspace inside the original algebra.
This elementary form of functional calculus gives the projection splitting
needed to construct a system of minimal projections.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


namespace Corners
open Gauge
variable [DecidableEq X]

abbrev SA (X : Type) [Fintype X] [DecidableEq X] := StarSubalgebra ℂ (Op X)

variable {A : SA X} {P Q H D : Op X}

structure Projection (A : SA X) (P : Op X) : Prop where
  mem : P ∈ A
  herm : Pᴴ = P
  idem : P * P = P

structure Atom (A : SA X) (P : Op X) : Prop extends Projection A P where
  ne_zero : P ≠ 0
  scalar : ∀ {B : Op X}, B ∈ A → ∃ c : ℂ, P * B * P = c • P


def rotateDiagonal (U : Rot X) (p : X → ℂ) : Op X :=
  Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal p)

theorem rotateDiagonal_one (U : Rot X) : rotateDiagonal U 1 = 1 := by
  rw [rotateDiagonal, Matrix.diagonal_one', map_one]

theorem rotateDiagonal_zero (U : Rot X) : rotateDiagonal U 0 = 0 := by
  rw [rotateDiagonal, Matrix.diagonal_zero', map_zero]

theorem rotateDiagonal_smul (U : Rot X) (c : ℂ) (p : X → ℂ) :
    rotateDiagonal U (c • p) = c • rotateDiagonal U p := by
  rw [rotateDiagonal, Matrix.diagonal_smul, map_smul]
  rfl

theorem rotateDiagonal_sub (U : Rot X) (p q : X → ℂ) :
    rotateDiagonal U (p - q) = rotateDiagonal U p - rotateDiagonal U q := by
  unfold rotateDiagonal
  rw [← map_sub, Matrix.diagonal_sub]
  rfl

theorem rotateDiagonal_mul (U : Rot X) (p q : X → ℂ) :
    rotateDiagonal U p * rotateDiagonal U q = rotateDiagonal U (p * q) := by
  unfold rotateDiagonal
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  rfl

theorem rotateDiagonal_star (U : Rot X) (p : X → ℂ) :
    (rotateDiagonal U p)ᴴ = rotateDiagonal U (star p) := by
  unfold rotateDiagonal
  rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]

theorem rotateDiagonal_injective (U : Rot X) : Function.Injective (rotateDiagonal U) :=
  (Unitary.conjStarAlgAut ℂ _ U).injective.comp Matrix.diagonal_injective

theorem interpolate {U : Rot X} {p : X → ℂ} (h : rotateDiagonal U p ∈ A)
    (z : ℂ) (s : Finset ℂ) :
    ∃ w : X → ℂ, rotateDiagonal U w ∈ A ∧ (∀ i, p i = z → w i = 1) ∧
      (∀ i, p i ≠ z → p i ∈ s → w i = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by rw [rotateDiagonal_one]; exact A.one_mem, fun _ _ => rfl, by simp⟩
  | @insert c s _ ih =>
    obtain ⟨w, hw, ht, hs⟩ := ih
    by_cases hcz : c = z
    · refine ⟨w, hw, ht, fun i hi hi' => hs i hi ?_⟩
      exact (Finset.mem_insert.mp hi').resolve_left (hcz ▸ hi)
    refine ⟨(z-c)⁻¹ • (w * (p - c • (1 : X → ℂ))), ?_, ?_, ?_⟩
    · rw [rotateDiagonal_smul, ← rotateDiagonal_mul, rotateDiagonal_sub,
        rotateDiagonal_smul, rotateDiagonal_one]
      exact A.smul_mem (A.mul_mem hw (A.sub_mem h (A.smul_mem A.one_mem _))) _
    · intro i hi
      simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ht i hi, hi,
        one_mul, mul_one]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hcz))
    · intro i hi hi'
      rcases Finset.mem_insert.mp hi' with hc | hc
      · simp [hc]
      · simp [hs i hi hc]

/-- The projector onto a chosen nonzero eigenspace belongs to the algebra. -/
theorem spectral_selection (hm : H ∈ A) (hh : H.IsHermitian) (hn : H ≠ 0) :
    ∃ (Q : Op X) (z : ℂ), Projection A Q ∧ Q ≠ 0 ∧ z ≠ 0 ∧ H * Q = z • Q := by
  classical
  let U := hh.eigenvectorUnitary
  let p : X → ℂ := fun i => hh.eigenvalues i
  have he : H = rotateDiagonal U p := hh.spectral_theorem
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    apply hn
    rw [he, show p = 0 from funext h, rotateDiagonal_zero]
  let w : X → ℂ := fun j => if p j = p i then 1 else 0
  have hw : rotateDiagonal U w ∈ A := by
    obtain ⟨v, hv, ht, hs⟩ := interpolate (show rotateDiagonal U p ∈ A from he ▸ hm)
      (p i) (Finset.univ.image p)
    have hvw : v = w := by
      funext j
      unfold w
      split
      · exact ht _ ‹_›
      · exact hs _ ‹_› (Finset.mem_image_of_mem p (Finset.mem_univ _))
    exact hvw ▸ hv
  refine ⟨rotateDiagonal U w, p i, ⟨hw, ?_, ?_⟩, ?_, hi, ?_⟩
  · rw [rotateDiagonal_star]
    congr 1
    funext j
    by_cases h : p j = p i <;> simp [w,h]
  · rw [rotateDiagonal_mul]
    congr 1
    funext j
    by_cases h : p j = p i <;> simp [w,h]
  · intro hz
    have hz' := (rotateDiagonal_injective U) (hz.trans (rotateDiagonal_zero U).symm)
    have he' := congrFun hz' i
    simp [w] at he'
  · rw [he, rotateDiagonal_mul, ← rotateDiagonal_smul]
    congr 1
    funext j
    by_cases h : p j = p i <;> simp [w,h]

theorem Projection.positive (h : Projection A P) : P.PosSemidef := by
  have hh := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [h.herm, h.idem] at hh

theorem Projection.trace_eq_rank (h : Projection A P) : trace P = (P.rank : ℂ) := by
  classical
  obtain ⟨U,p,hp⟩ := diagonalize h.positive
  have hi : p * p = p := by
    apply Matrix.diagonal_injective
    change Matrix.diagonal (fun i => p i * p i) = Matrix.diagonal p
    rw [← Matrix.diagonal_mul_diagonal, ← hp, ← sand_mul, h.idem]
  rw [diagonal_rank hp, ← trace_sand U, hp, Matrix.trace_diagonal, Fintype.card_subtype,
    ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : p i = 0
  · simp [hz]
  split
  · exact mul_left_cancel₀ hz ((congrFun hi i).trans (mul_one _).symm)
  · contradiction

theorem Projection.right_eq (hp : Projection A P) (hq : Projection A Q) (h : P * Q = Q) :
    Q * P = Q := by
  simpa only [Matrix.conjTranspose_mul, hp.herm, hq.herm] using congrArg Matrix.conjTranspose h

theorem Projection.complement (hp : Projection A P) (hq : Projection A Q) (h : P * Q = Q) :
    Projection A (P - Q) := by
  refine ⟨A.sub_mem hp.mem hq.mem, ?_, ?_⟩
  · rw [Matrix.conjTranspose_sub, hp.herm, hq.herm]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hp.idem, h, hp.right_eq hq h,
      hq.idem, sub_self, sub_zero]

theorem Projection.add_rank (hp : Projection A P) (hq : Projection A Q) (h : P * Q = Q) :
    Q.rank + (P - Q).rank = P.rank := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add, ← hp.trace_eq_rank, ← hq.trace_eq_rank,
    ← (hp.complement hq h).trace_eq_rank, Matrix.trace_sub, add_sub_cancel]

theorem Projection.rank_pos (h : Projection A P) (hn : P ≠ 0) : 0 < P.rank := by
  apply Nat.pos_of_ne_zero
  intro hz
  apply hn
  exact h.positive.trace_eq_zero_iff.mp (by rw [h.trace_eq_rank, hz, Nat.cast_zero])

/-- Every Hermitian nonscalar element in a corner cuts two smaller projections.
The chosen projection commutes with the cutting operator. -/
theorem split_hermitian (hp : Projection A P) (hm : H ∈ A) (hh : H.IsHermitian)
    (hs : P * H = H) (hn : ¬∃ c : ℂ, H = c • P) :
    ∃ Q, Projection A Q ∧ Q ≠ 0 ∧ Q ≠ P ∧ P * Q = Q ∧ H * Q = Q * H := by
  have h0 : H ≠ 0 := fun h => hn ⟨0, h.trans (zero_smul _ _).symm⟩
  obtain ⟨Q,z,hq,hqn,hz,he⟩ := spectral_selection hm hh h0
  have hsp : H * P = H := by
    simpa only [Matrix.conjTranspose_mul, hp.herm, hh.eq] using congrArg Matrix.conjTranspose hs
  have hpq : P * Q = Q := by
    apply smul_right_injective (Op X) hz
    change z • (P * Q) = z • Q
    rw [← Matrix.mul_smul, ← he, ← Matrix.mul_assoc, hs]
  have hzne : star z = z := by
    have htrace : trace (H * Q) = star (trace (H * Q)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hh.eq, hq.herm,
        Matrix.trace_mul_comm]
    rw [he, Matrix.trace_smul, hq.trace_eq_rank, smul_eq_mul, star_mul, star_natCast,
      mul_comm _ (star z)] at htrace
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (hq.rank_pos hqn).ne') htrace.symm
  refine ⟨Q,hq,hqn,fun h => hn ⟨z, ?_⟩, hpq, ?_⟩
  · rw [h, hsp] at he
    exact he
  · have hs' := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul, hh.eq, hq.herm, Matrix.conjTranspose_smul, hzne, hq.herm] at hs'
    exact he.trans hs'.symm

end Corners
end Holant.Channel