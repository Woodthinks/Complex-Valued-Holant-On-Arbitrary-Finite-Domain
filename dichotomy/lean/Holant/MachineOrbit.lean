import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Removing identity vertices from a permutation

The map stop fixes a retained point and follows the permutation
elsewhere. After n steps it has reached the first retained point if
one exists in the cycle. In an empty cycle its least point represents
the entire cycle. All searches therefore have an explicit unary bound.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Orbit

variable {n : ℕ}

theorem shorten (f : Fin n → Fin n) (i : Fin n) (k : ℕ) :
    ∃ j < n, f^[j] i = f^[k] i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k < n
    · exact ⟨k,e,rfl⟩
    obtain ⟨x,y,ne,p⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (k+1) => f^[j.val] i) (by simp; omega)
    have step (a b : Fin (k+1)) (lt : a < b) (h : f^[a.val] i = f^[b.val] i) :
        ∃ j < n, f^[j] i = f^[k] i := by
      have t : a.val < b.val := lt
      obtain ⟨j,hj,hk⟩ := ih (k-b.val+a.val) (by omega)
      refine ⟨j,hj,hk.trans ?_⟩
      rw [Function.iterate_add_apply,h,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
    exact (lt_or_gt_of_ne ne).elim (fun lt => step x y lt p) (fun lt => step y x lt p.symm)

variable (π : Equiv.Perm (Fin n))

def cycle (i : Fin n) : Finset (Fin n) :=
  Finset.univ.image (fun j : Fin n => (⇑π)^[j.val] i)

theorem mem_cycle (i : Fin n) (k : ℕ) : (⇑π)^[k] i ∈ cycle π i := by
  obtain ⟨j,hj,e⟩ := shorten π i k
  exact Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,e⟩

theorem start (i : Fin n) : i ∈ cycle π i := mem_cycle π i 0

theorem back (i : Fin n) : ∃ k, (⇑π)^[k] (π i) = i := by
  obtain ⟨j,hj,e⟩ := shorten π i n
  refine ⟨n-j-1,(π.injective.iterate j) ?_⟩
  rw [← Function.iterate_succ_apply,← Function.iterate_add_apply,
    show j + (n-j-1+1) = n by omega,e]

theorem shifted (i : Fin n) : cycle π (π i) = cycle π i := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact mem_cycle π i (j.val+1)
  · intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k,e⟩ := back π i
    simpa only [Function.iterate_add_apply,e] using mem_cycle π (π i) (j.val+k)

theorem equal_cycles {i j : Fin n} (h : j ∈ cycle π i) : cycle π j = cycle π i := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  generalize k.val = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',shifted,ih]

variable (p : Fin n → Bool)

def stop (i : Fin n) := if p i then i else π i
def settle (i : Fin n) := (stop π p)^[n] i
def seen (i : Fin n) : Prop := ∃ j ∈ cycle π i, p j = true
def bare (i : Fin n) : Prop := ∀ j ∈ cycle π i, p j = false ∧ i ≤ j

theorem stopped {i : Fin n} (h : p i = true) (j : ℕ) : (stop π p)^[j] i = i :=
  Function.iterate_fixed (by simp [stop,h]) _

theorem reached {i : Fin n} (h : seen π p i) : p (settle π p i) = true := by
  obtain ⟨v,hv,q⟩ := h
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
  have aux (j : ℕ) (u : Fin n) (hj : p ((⇑π)^[j] u) = true) :
      p ((stop π p)^[j] u) = true := by
    induction j generalizing u with
    | zero => exact hj
    | succ j ih =>
      by_cases e : p u = true
      · rw [stopped π p e,e]
      rw [Function.iterate_succ_apply,show stop π p u = π u by simp [stop,e]]
      exact ih _ hj
  have e := aux _ _ q
  unfold settle
  have r := congrArg (fun j => (stop π p)^[j] i) (Nat.sub_add_cancel k.isLt.le)
  rw [← r,Function.iterate_add_apply,stopped π p e,e]

theorem settle_mem (i : Fin n) : settle π p i ∈ cycle π i := by
  have aux (k : ℕ) : (stop π p)^[k] i ∈ cycle π i := by
    induction k with
    | zero => exact start _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      unfold stop
      split
      · exact ih
      · rw [← equal_cycles π ih]
        exact mem_cycle _ _ 1
  exact aux _

def least (i : Fin n) : Fin n := (cycle π i).min' ⟨i,start π i⟩

def root (i : Fin n) : Fin n :=
  if p (settle π p i) then settle π p i else least π i

theorem root_active {i : Fin n} (h : p i = true) : root π p i = i := by
  simp [root,settle,stopped π p h,h]

theorem settle_step {i : Fin n} (h : p i = false) (e : seen π p i) :
    settle π p (π i) = settle π p i := by
  have fix : stop π p (settle π p i) = settle π p i := by simp [stop,reached π p e]
  change (stop π p)^[n] (π i) = _
  rw [show π i = stop π p i by simp [stop,h],← Function.iterate_succ_apply,
    Function.iterate_succ_apply']
  exact fix

theorem root_step {i : Fin n} (h : p i = false) : root π p (π i) = root π p i := by
  by_cases e : seen π p i
  · simp only [root,settle_step π p h e,ite_eq_left (reached π p e)]
  · have q : ¬ seen π p (π i) := by simpa only [seen,shifted] using e
    have x : p (settle π p i) ≠ true := fun g => e ⟨_,settle_mem _ _ _,g⟩
    have y : p (settle π p (π i)) ≠ true := fun g => q ⟨_,settle_mem _ _ _,g⟩
    rw [root,ite_eq_right y,root,ite_eq_right x]
    unfold least
    exact le_antisymm
      (Finset.min'_le _ _ (by rw [shifted]; exact Finset.min'_mem _ _))
      (Finset.min'_le _ _ (by rw [← shifted π i]; exact Finset.min'_mem _ _))

end Holant.Oracle.Orbit
