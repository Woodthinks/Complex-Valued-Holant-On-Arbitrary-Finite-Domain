import Holant.SpecializationFixed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Simultaneous scalar specialization on the entries of a finite matrix. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Filter Matrix
open scoped Kronecker

variable {I J K L : Type}

def entry (k : Index) (M : Matrix I J ℂ) := Matrix.of fun i j => sub k (M i j)

theorem entry_alg (k : Index) (M : Matrix I J ℂ) (i j) : IsAlgebraic ℚ (entry k M i j) :=
  algebraic _ _

theorem entry_zero : ∀ᶠ k in along, entry k (0 : Matrix I J ℂ) = 0 := by
  filter_upwards [sub_zero] with k h
  ext i j
  exact h

theorem entry_one [DecidableEq I] : ∀ᶠ k in along, entry k (1 : Matrix I I ℂ) = 1 := by
  filter_upwards [sub_zero,sub_one] with k h g
  ext i j
  simp only [entry,Matrix.of_apply,Matrix.one_apply]
  split <;> assumption

theorem entry_ne {M : Matrix I J ℂ} (h : M ≠ 0) : ∀ᶠ k in along, entry k M ≠ 0 := by
  obtain ⟨i,j,he⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! e
    exact h (Matrix.ext e)
  filter_upwards [sub_ne he] with k hk
  exact fun hz => hk (congrArg (fun N => N i j) hz)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem entry_eq {M : Matrix I J ℂ} {U : Index → Matrix I J ℂ}
    (h : ∀ i j, Tracks (M i j) (fun k => U k i j)) :
    ∀ᶠ k in along, entry k M = U k := by
  have a : ∀ᶠ k in along, ∀ i j, sub k (M i j) = U k i j :=
    eventually_all.mpr (fun i => eventually_all.mpr (h i))
  exact a.mono (fun _ hk => Matrix.ext hk)

theorem entry_mul (M : Matrix I J ℂ) (N : Matrix J K ℂ) :
    ∀ᶠ k in along, entry k (M * N) = entry k M * entry k N := by
  apply entry_eq
  intro i j
  simp only [Matrix.mul_apply]
  apply Tracks.sum
  intro t
  exact (Tracks.own _).mul (Tracks.own _)

theorem entry_adj (M : Matrix I J ℂ) :
    ∀ᶠ k in along, entry k (Mᴴ) = (entry k M)ᴴ := by
  apply entry_eq
  intro i j
  exact sub_star (M j i)

theorem entry_pair (M : Matrix I J ℂ) (N : Matrix K L ℂ) :
    ∀ᶠ k in along, entry k (M ⊗ₖ N) = (entry k M) ⊗ₖ (entry k N) := by
  apply entry_eq
  intro i j
  exact sub_mul (M i.1 j.1) (N i.2 j.2)

theorem entry_sum (M : K → Matrix I J ℂ) :
    ∀ᶠ k in along, entry k (∑ i, M i) = ∑ i, entry k (M i) := by
  apply entry_eq
  intro i j
  simp only [Matrix.sum_apply]
  exact sub_sum (fun t => M t i j)

theorem entry_unit [DecidableEq I] {M : Matrix I I ℂ} (h : IsUnit M) :
    ∀ᶠ k in along, IsUnit (entry k M) := by
  obtain ⟨g,rfl⟩ := h
  filter_upwards [entry_mul g.val g.inv,entry_mul g.inv g.val,entry_one (I := I)]
    with k h₁ h₂ ho
  exact ⟨⟨_,_,h₁.symm.trans (by rw [g.val_inv,ho]),h₂.symm.trans (by rw [g.inv_val,ho])⟩,rfl⟩

end Holant.Specialization
