import Holant.ClassicalFlowPeer

/-!
# The involution of pure pairs at an occupied branch

A potential that increases weakly at every paired leg increases in
total. Equality forces equality along each individual pair.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli
namespace Change.Ready

open Matrix
open scoped ComplexOrder Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} (h : Ready f)

def Adjacent (i j : I) := (h.Free i ∧ i = j) ∨ h.Bond i j

theorem adjacent (i : I) : ∃ j, h.Adjacent i j := by
  by_cases hi : h.Free i
  · exact ⟨i,.inl ⟨hi,rfl⟩⟩
  exact (not_forall_not.mp hi).imp (fun _ => Or.inr)

theorem unique_adjacent {i j k : I} (a : h.Adjacent i j) (b : h.Adjacent i k) : j = k := by
  rcases a with ⟨hi,rfl⟩|ha <;> rcases b with ⟨hk,rfl⟩|hb
  · rfl
  · exact (hi _ hb).elim
  · exact (hk _ ha).elim
  exact ha.unique hb

theorem reverse_adjacent {i j : I} (a : h.Adjacent i j) : h.Adjacent j i := by
  rcases a with ⟨hi,rfl⟩|ha
  · exact .inl ⟨hi,rfl⟩
  exact .inr ha.flip

def pairing : Equiv.Perm I :=
  let k := fun i => (h.adjacent i).choose
  let g : Function.Involutive k := fun i =>
    h.unique_adjacent (h.adjacent (k i)).choose_spec
      (h.reverse_adjacent (h.adjacent i).choose_spec)
  ⟨k,k,g,g⟩

theorem matched (i : I) : h.Adjacent i (h.pairing i) := (h.adjacent i).choose_spec

variable (F G : I → ℂ) (hr : ∀ i j, h.Adjacent i j → F i ≤ G j)

include hr in
theorem pair_le : ∑ i, F i ≤ ∑ i, G i := by
  rw [← Equiv.sum_comp h.pairing G]
  exact Finset.sum_le_sum fun i _ => hr _ _ (h.matched i)

include hr in
theorem pair_tight (he : ∑ i, F i = ∑ i, G i) {i j : I} (a : h.Adjacent i j) :
    F i = G j := by
  have hq : ∑ k, (G (h.pairing k) - F k) = 0 := by
    rw [Finset.sum_sub_distrib,Equiv.sum_comp h.pairing,he,sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sub_nonneg.mpr (hr _ _ (h.matched k)))).mp hq i (Finset.mem_univ _)
  rw [h.unique_adjacent (h.matched i) a] at hz
  exact (sub_eq_zero.mp hz).symm

end Change.Ready

end Holant.Pauli

