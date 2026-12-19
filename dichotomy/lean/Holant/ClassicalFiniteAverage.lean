import Holant.ClassicalFiniteSign

/-!
# Averaging over a fixed multiplication table

Close representations on a common table are related by averaging. A
common zero pattern keeps track of any label decomposition transported
by the group.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

variable {I X L : Type} [Fintype X] [DecidableEq X]

structure Model (p : I → Equiv.Perm I) (s : I → X → X → Bool) (A : I → Op X) : Prop where
  unit : ∀ i, (A i)ᴴ * A i = 1
  mul : ∀ i j, A i * A j = A (p i j)
  zeros : ∀ i x y, s i x y = false → A i x y = 0

variable {p : I → Equiv.Perm I} {s : I → X → X → Bool} {A B : I → Op X}

def Model.rot (h : Model p s A) (i : I) : Rot X :=
  ⟨A i, Matrix.mem_unitaryGroup_iff'.mpr (h.unit i)⟩

theorem Model.inverse (h : Model p s A) (i : I) : A i * (A i)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (h.rot i).property

variable [Fintype I]

def avg (A B : I → Op X) : Op X := ∑ i, B i * (A i)ᴴ

theorem Model.self [Nonempty I] (h : Model p s A) : IsUnit (avg A A) := by
  simp only [avg,h.inverse,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := I))
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,Matrix.det_one,mul_one]
  exact (isUnit_iff_ne_zero.mpr hn).pow _

theorem Model.intertwine (h : Model p s A) (g : Model p s B) (i : I) :
    B i * avg A B = avg A B * A i := by
  rw [avg,Matrix.mul_sum,Matrix.sum_mul]
  refine Fintype.sum_equiv (p i) _ _ fun j => ?_
  rw [← Matrix.mul_assoc, g.mul, ← h.mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc _ _ (A i), Matrix.mul_assoc, h.unit, mul_one]

theorem Model.labels {ℓ : X → L} (h : Model p s A) (g : Model p s B)
    (hl : ∀ i x y z, s i x z = true → s i y z = true → ℓ x = ℓ y) :
    Preserves ℓ (avg A B) := by
  intro x y e
  rw [avg,Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Matrix.conjTranspose_apply]
  cases ex : s i x z with
  | false => rw [g.zeros i x z ex,zero_mul]
  | true =>
    cases ey : s i y z with
    | false => rw [h.zeros i y z ey,star_zero,mul_zero]
    | true => exact (e (hl i x y z ex ey)).elim

theorem Model.conjugate {ℓ : X → L} (h : Model p s A) (g : Model p s B)
    (hl : ∀ i x y z, s i x z = true → s i y z = true → ℓ x = ℓ y)
    (hu : IsUnit (avg A B)) :
    ∃ U : Rot X, Preserves ℓ U.val ∧ ∀ i, U.val * A i * U.valᴴ = B i := by
  let U := polar (avg A B) hu
  refine ⟨U,(h.labels g hl).polar_eq hu,fun i => ?_⟩
  have w : B i * U.val = U.val * A i :=
    polar_intertwine _ hu (h.rot i) (g.rot i) (h.intertwine g i)
  have u : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [← w, Matrix.mul_assoc,u,mul_one]

end FiniteForm

end Holant.Pauli

