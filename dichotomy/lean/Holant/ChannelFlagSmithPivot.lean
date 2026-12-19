import Holant.ChannelFlagSmithMoves

/-!
# A maximal entry clears its row and column

No discreteness of the valuation is used. The maximal pivot divides
every coefficient in the active square over the valuation ring.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

open Finset Matrix
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D] [CommRing R]


def Apart (s : Finset D) (M : Matrix D D K) :=
  ∀ i j, i ≠ j → i ∉ s ∨ j ∉ s → M i j = 0

variable {M : Matrix D D K} {s : Finset D} {a b : D}

omit [Fintype D] [DecidableEq D] in
theorem Apart.trans (h : Apart s M) : Apart s M.transpose :=
  fun _ _ e p => h _ _ e.symm p.symm

omit [Fintype D] in
theorem Apart.after (h : Apart s M) (hc : ∀ i, i ≠ a → M i a = 0)
    (hr : ∀ j, j ≠ a → M a j = 0) : Apart (s.erase a) M := by
  intro i j hn hm
  by_cases hi : i = a
  · subst i
    exact hr _ hn.symm
  by_cases hj : j = a
  · subst j
    exact hc _ hn
  exact h i j hn (by simpa [hi,hj] using hm)

variable (A : ValuationSubring K)

theorem swap_pivot (h : Apart s M) (ha : a ∈ s) (hb : b ∈ s) :
    Apart s (M * A.subtype.mapMatrix (perm (Equiv.swap a b)).val) := by
  intro i j hn hm
  rw [perm_action]
  by_cases hj : j = a
  · subst j
    rw [Equiv.swap_apply_left]
    have hi := hm.resolve_right (not_not.mpr ha)
    exact h _ _ (fun e => hi (e ▸ hb)) (.inl hi)
  by_cases hk : j = b
  · subst j
    rw [Equiv.swap_apply_right]
    have hi := hm.resolve_right (not_not.mpr hb)
    exact h _ _ (fun e => hi (e ▸ ha)) (.inl hi)
  rw [Equiv.swap_apply_of_ne_of_ne hj hk]
  exact h _ _ hn hm

theorem eliminate (h : Apart s M) (ha : a ∈ s)
    (hp : ∀ i ∈ s, A.valuation (M i a) ≤ A.valuation (M a a)) :
    ∃ U : (Matrix D D A)ˣ, let N := A.subtype.mapMatrix U.val * M
      Apart s N ∧ (∀ i, i ≠ a → N i a = 0) ∧ (∀ j, N a j = M a j) ∧
        ∀ j, M a j = 0 → ∀ i, N i j = M i j := by
  have ratio (i : D) : ∃ c : A,
      (i = a ∨ i ∉ s → c = 0) ∧ (i ≠ a → (c : K) * M a a = M i a) := by
    by_cases hi : i = a
    · exact ⟨0,fun _ => rfl,fun h => False.elim (h hi)⟩
    by_cases hs : i ∈ s
    · obtain ⟨c,hc⟩ := (A.valuation_le_iff _ _).mp (hp i hs)
      exact ⟨c,fun he => False.elim ((he.resolve_left hi) hs),fun _ => hc⟩
    · exact ⟨0,fun _ => rfl,fun _ => by simp [h _ _ hi (.inl hs)]⟩
  choose v hv using ratio
  have hz := (hv a).1 (.inl rfl)
  refine ⟨clearRows a v hz,?_,?_,?_,?_⟩
  · intro i j e he
    rw [clear_action,h i j e he]
    rcases he with hi|hj
    · rw [(hv i).1 (.inr hi),map_zero,zero_mul,sub_zero]
    · rw [h a j (fun eq => hj (eq ▸ ha)) (.inr hj),mul_zero,sub_zero]
  · intro i hi
    rw [clear_action]
    exact sub_eq_zero.mpr ((hv i).2 hi).symm
  · intro j
    rw [clear_action,hz,map_zero,zero_mul,sub_zero]
  · intro j hj i
    rw [clear_action,hj,mul_zero,sub_zero]


end Smith

end Holant.Channel.Filtration