import Holant.ClassicalToralTrace

/-!
# Support transport of spaces of real functions

The relation is invariant under multiplication by nonzero row and
column weights. It composes on rectangular products independently
of cancellations in those products.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel
open scoped Classical

variable {X Y Z : Type}
  {L : Submodule ℝ (X → ℝ)} {K : Submodule ℝ (Y → ℝ)} {J : Submodule ℝ (Z → ℝ)}
  {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}

def Carries (L : Submodule ℝ (X → ℝ)) (K : Submodule ℝ (Y → ℝ))
    (M : Matrix X Y ℂ) : Prop :=
  ∀ p ∈ L, ∃ q ∈ K, ∀ x y, M x y ≠ 0 → p x = q y

structure Preserves (L : Submodule ℝ (X → ℝ)) (K : Submodule ℝ (Y → ℝ))
    (M : Matrix X Y ℂ) : Prop where
  there : Carries L K M
  back : Carries K L Mᵀ

theorem Preserves.refl [DecidableEq X] (L : Submodule ℝ (X → ℝ)) : Preserves L L 1 := by
  have h : Carries L L 1 := by
    intro p hp
    exact ⟨p,hp,fun _ _ e => congrArg p (by simpa [Matrix.one_apply] using e)⟩
  exact ⟨h,by rw [Matrix.transpose_one]; exact h⟩

theorem Carries.mono (h : Carries L K M) {M' : Matrix X Y ℂ}
    (e : ∀ x y, M' x y ≠ 0 → M x y ≠ 0) : Carries L K M' := by
  intro p hp
  obtain ⟨q,hq,g⟩ := h p hp
  exact ⟨q,hq,fun x y hn => g x y (e x y hn)⟩

theorem Preserves.mono (h : Preserves L K M) {M' : Matrix X Y ℂ}
    (e : ∀ x y, M' x y ≠ 0 → M x y ≠ 0) : Preserves L K M' :=
  ⟨h.there.mono e,h.back.mono (fun y x => e x y)⟩

theorem Preserves.transpose (h : Preserves L K M) : Preserves K L Mᵀ :=
  ⟨h.back,by rw [Matrix.transpose_transpose]; exact h.there⟩

theorem Preserves.adjoint (h : Preserves L K M) : Preserves K L Mᴴ :=
  h.transpose.mono fun _ _ e => star_ne_zero.mp e

theorem Preserves.smul (h : Preserves L K M) (c : ℂ) : Preserves L K (c • M) :=
  h.mono fun _ _ e => right_ne_zero_of_mul e

theorem Carries.mul [Fintype Y] (h : Carries L K M) (g : Carries K J N) :
    Carries L J (M * N) := by
  intro p hp
  obtain ⟨q,hq,a⟩ := h p hp
  obtain ⟨r,hr,b⟩ := g q hq
  refine ⟨r,hr,fun x z hx => ?_⟩
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact (a x y (left_ne_zero_of_mul hy)).trans (b y z (right_ne_zero_of_mul hy))

theorem Preserves.mul [Fintype Y] (h : Preserves L K M) (g : Preserves K J N) :
    Preserves L J (M * N) :=
  ⟨h.there.mul g.there, by rw [Matrix.transpose_mul]; exact g.back.mul h.back⟩

theorem Preserves.same (h : Preserves L K M) (x x' : X) (y : Y)
    (hx : M x y ≠ 0) (hx' : M x' y ≠ 0) :
    ∀ p ∈ L, p x = p x' := by
  intro p hp
  obtain ⟨q,_,a⟩ := h.there p hp
  exact (a x y hx).trans (a x' y hx').symm

end Slot.Toral

end Holant.Pauli

