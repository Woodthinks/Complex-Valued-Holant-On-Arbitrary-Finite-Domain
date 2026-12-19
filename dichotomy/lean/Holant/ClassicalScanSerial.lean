import Holant.ClassicalScanReset

/-!
# Stable slot ordinals

The first child inherits the address of the split slot. The second
child is appended after all pre-existing slots, including trivial ones.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

variable {I : Type} [Fintype I] [DecidableEq I] (i : I)

theorem added_card : Fintype.card (added i) = Fintype.card I + 1 := by
  unfold added
  rw [Fintype.card_option,Fintype.card_option,Fintype.card_coe,
    Finset.card_compl,Finset.card_singleton]
  have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

def childTag (tag : I → ℕ) : added i → ℕ
  | none => tag i
  | some none => Fintype.card I
  | some (some j) => tag j.val

variable {tag : I → ℕ} (h : Function.Injective tag)
  (k : ∀ j, tag j < Fintype.card I)

include h k in
theorem childTag_injective : Function.Injective (childTag i tag) := by
  have hn (x : ({i}ᶜ : Finset I)) : x.val ≠ i := by simpa only [Finset.mem_compl,Finset.mem_singleton] using x.property
  rintro (_|(_|a)) (_|(_|b)) he <;> simp only [childTag] at he
  · rfl
  · exact ((k i).ne he).elim
  · exact (hn b (h he.symm)).elim
  · exact ((k i).ne he.symm).elim
  · rfl
  · exact ((k b.val).ne he.symm).elim
  · exact (hn a (h he)).elim
  · exact ((k a.val).ne he).elim
  · rw [show a = b from Subtype.ext (h he)]

include k in
theorem childTag_bound (j : added i) : childTag i tag j < Fintype.card (added i) := by
  rw [added_card]
  rcases j with _|(_|x)
  · exact (k i).trans (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _
  exact (k x.val).trans (Nat.lt_succ_self _)

end Slot

namespace Slot.Grid

open Conditional

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X}

theorem atomic_room (h : Sectors E) (B : Conditional.Basis E) (hj : Nonempty J) :
    Fintype.card (atomic B).I + (atomic B).cost ≤ Fintype.card X := by
  let _ := hj
  have h' : ∑ j, B.n j = Fintype.card B.Index := by
    change _ = Fintype.card (Σ j, Fin (B.n j))
    simp only [Fintype.card_sigma,Fintype.card_fin]
  refine le_trans (b := ∑ j, B.n j) ?_ ?_
  · have h1 : Fintype.card (atomic B).I ≤ ∑ _ : J, (1 : ℕ) := by
      change Fintype.card Unit ≤ _
      simpa using (show 1 ≤ Fintype.card J from Fintype.card_pos)
    refine (Nat.add_le_add_right h1 _).trans ?_
    rw [cost,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    change 1 + (∑ _ : Unit, (Fintype.card (Fin (B.n j)) - 1)) ≤ _
    rw [Fintype.sum_unique,Fintype.card_fin]
    have he := B.live j
    omega
  rw [h',← Matrix.rank_one (R := ℂ) (n := B.Index),← B.isometry h]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

end Slot.Grid

end Holant.Pauli

