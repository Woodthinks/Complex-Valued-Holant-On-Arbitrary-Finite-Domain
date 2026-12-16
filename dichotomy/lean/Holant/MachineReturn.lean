import Holant.MachineOrbit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# First return permutation and free circles

The shift permutes all slots. Its contribution on the unused slots
cancels from both sides of a sum, so the first-return map permutes the
retained slots. Every empty cycle contributes one free color.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Orbit
open scoped Classical

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n → Bool)

abbrev Kept (p : Fin n → Bool) := {i // p i = true}
abbrev Free := {i // bare π p i}

theorem absent {i : Fin n} (h : p (settle π p i) ≠ true) :
    ∀ j ∈ cycle π i, p j = false := by
  intro j hj
  exact Bool.eq_false_iff.mpr (fun e => h (reached π p ⟨j,hj,e⟩))

theorem bare_least {i : Fin n} (h : p (settle π p i) ≠ true) :
    bare π p (least π i) := by
  have e : least π i ∈ cycle π i := Finset.min'_mem _ _
  intro j hj
  rw [equal_cycles π e] at hj
  exact ⟨absent π p h j hj,Finset.min'_le _ _ hj⟩

theorem root_bare {i : Fin n} (h : bare π p i) : root π p i = i := by
  have r : p (settle π p i) = false := (h _ (settle_mem π p i)).1
  simp only [root,r,Bool.false_eq_true,ite_false]
  exact le_antisymm (Finset.min'_le _ _ (start _ _)) (h _ (Finset.min'_mem _ _)).2

theorem consistent {D : Type} (f : Fin n → D)
    (h : ∀ i, p i = false → f (π i) = f i) (i : Fin n) :
    f (root π p i) = f i := by
  have e (k : ℕ) : f ((stop π p)^[k] i) = f i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      unfold stop
      split
      · exact ih
      · exact (h _ (Bool.eq_false_iff.mpr (by assumption))).trans ih
  unfold root
  split
  · exact e _
  rename_i b
  have g (k : ℕ) : f ((⇑π)^[k] i) = f i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (h _ (absent π p b _ (mem_cycle π i k))).trans ih
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp
    (show least π i ∈ cycle π i from Finset.min'_mem _ _)
  rw [← hk]
  exact g _

def step (i : Kept p) : Kept p :=
  ⟨settle π p (π i.val),reached π p ⟨i.val,by rw [shifted]; exact start _ _,i.property⟩⟩

theorem root_step_active (i : Kept p) : root π p (π i.val) = (step π p i).val := by
  rw [root,ite_eq_left (show p (settle π p (π i.val)) = true from (step π p i).property)]
  rfl

theorem step_sum (f : Fin n → ℕ) (h : ∀ i, p i = false → f (π i) = f i) :
    (∑ i : Kept p, f (π i.val)) = ∑ i : Kept p, f i.val := by
  have r := Equiv.sum_comp π f
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i = true),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i = true) f] at r
  have neg : (∑ i ∈ Finset.univ.filter (fun i => ¬p i = true), f (π i)) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬p i = true), f i :=
    Finset.sum_congr rfl (fun i hi => h i (Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2))
  rw [neg] at r
  have q := Nat.add_right_cancel r
  rw [Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter (fun x => p x = true) ↔
    p i = true), Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter
      (fun x => p x = true) ↔ p i = true)] at q
  exact q

theorem step_surjective : Function.Surjective (step π p) := by
  intro i
  by_contra he
  let f := fun j => if root π p j = i.val then 1 else (0 : ℕ)
  have h (k) (hk : p k = false) : f (π k) = f k := by simp [f,root_step π p hk]
  have e (j : Kept p) : f (π j.val) = 0 := by
    simp only [f,root_step_active]
    exact ite_eq_right (fun h => he ⟨j,Subtype.ext h⟩)
  have q := step_sum π p f h
  simp only [e,Finset.sum_const_zero] at q
  have r := (Finset.single_le_sum (f := fun j : Kept p => f j.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans q.ge
  simp [f,root_active π p i.property] at r

def induced : Equiv.Perm (Kept p) :=
  Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (step_surjective π p))

end Holant.Oracle.Orbit
