import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Elementary symmetric sums for the division-free Le Verrier recurrence.
Counting marked subsets supplies the trace identity. Zero eigenvalues are
allowed and only the last nonzero coefficient is used. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Leverrier
open Finset
variable {I : Type} [DecidableEq I] (x : I → ℂ)

def sym (k : ℕ) (s : Finset I) := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

omit [DecidableEq I] in
theorem sym_zero (s : Finset I) : sym x 0 s = 1 := by simp [sym]

theorem leaving (s : Finset I) (i : I) (k : ℕ) :
    sym x k (s.erase i) =
      ∑ t ∈ s.powersetCard k, if i ∈ t then 0 else ∏ j ∈ t, x j := by
  have e : (s.erase i).powersetCard k = (s.powersetCard k).filter (fun t => i ∉ t) := by
    ext t
    rw [mem_filter,mem_powersetCard,mem_powersetCard,subset_erase]
    tauto
  simp only [sym,e,sum_filter,ite_not]

theorem marked (s : Finset I) {i : I} (hi : i ∈ s) (k : ℕ) :
    x i * sym x k (s.erase i) =
      ∑ t ∈ s.powersetCard (k+1), if i ∈ t then ∏ j ∈ t, x j else 0 := by
  unfold sym
  rw [← sum_filter,Finset.mul_sum]
  apply sum_bij (fun t _ => insert i t)
  · intro t ht
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
    obtain ⟨h1,h2⟩ := subset_erase.mp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi h1,by rw [card_insert_of_notMem h2,hk]⟩,mem_insert_self _ _⟩
  · intro u hu v hv h
    have h1 := (subset_erase.mp (mem_powersetCard.mp hu).1).2
    have h2 := (subset_erase.mp (mem_powersetCard.mp hv).1).2
    simpa [h1,h2] using congrArg (fun t : Finset I => t.erase i) h
  · intro t ht
    obtain ⟨ht,hit⟩ := mem_filter.mp ht
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp ht
    refine ⟨t.erase i,mem_powersetCard.mpr ⟨erase_subset_erase _ h1,?_⟩,insert_erase hit⟩
    rw [card_erase_of_mem hit,h2,Nat.add_sub_cancel]
  · intro t ht
    exact (prod_insert (subset_erase.mp (mem_powersetCard.mp ht).1).2).symm

theorem sym_step (s : Finset I) {i : I} (hi : i ∈ s) (k : ℕ) :
    sym x (k+1) s - x i * sym x k (s.erase i) = sym x (k+1) (s.erase i) := by
  rw [marked x s hi,leaving]
  unfold sym
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by split <;> simp

variable [Fintype I]

theorem marked_sum (k : ℕ) :
    ∑ i, x i * sym x k (univ.erase i) = ((k+1 : ℕ) : ℂ) * sym x (k+1) univ := by
  simp only [marked x univ (mem_univ _)]
  rw [Finset.sum_comm,sym,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← sum_filter]
  simp [(mem_powersetCard.mp hs).2]

def live := univ.filter fun i => x i ≠ 0

omit [DecidableEq I] in
theorem sym_full : sym x (live x).card univ = ∏ i ∈ live x, x i := by
  unfold sym
  rw [sum_eq_single (live x)]
  · intro t ht hn
    have hns : ¬ t ⊆ live x := fun h => hn (eq_of_subset_of_card_le h
      (mem_powersetCard.mp ht).2.ge)
    obtain ⟨i,hi,he⟩ := not_subset.mp hns
    exact prod_eq_zero hi (by simpa [live] using he)
  · intro h
    exact (h (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)).elim

omit [DecidableEq I] in
theorem sym_rank_ne : sym x (live x).card univ ≠ 0 := by
  rw [sym_full]
  exact Finset.prod_ne_zero_iff.mpr fun _ h => (mem_filter.mp h).2

theorem sym_vanish {k : ℕ} {s : Finset I} (hs : (live x ∩ s).card < k) :
    sym x k s = 0 := by
  apply sum_eq_zero
  intro t ht
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp ht
  have hns : ¬ t ⊆ live x := fun h =>
    (not_lt.mpr ((h2.ge).trans (card_le_card (subset_inter h h1)))) hs
  obtain ⟨i,hi,he⟩ := not_subset.mp hns
  exact prod_eq_zero hi (by simpa [live] using he)

theorem sym_drop (i : I) : x i * sym x (live x).card (univ.erase i) = 0 := by
  by_cases hi : x i = 0
  · rw [hi,zero_mul]
  · rw [sym_vanish x, mul_zero]
    apply card_lt_card
    exact ⟨inter_subset_left,fun h => notMem_erase i _
      (mem_inter.mp (h (show i ∈ live x from mem_filter.mpr ⟨mem_univ _,hi⟩))).2⟩

end Holant.Leverrier
