import Holant.ClassicalGrid

/-!
# Minimizing the remaining slot dimensions

Splitting an ab-dimensional slot into dimensions a and b decreases
its cost by exactly (a-1)(b-1). The minimum controls every parent
label simultaneously and is preserved by reversing the edge.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open Change Conditional Replay

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X}
  {testGate : Op (X × X) → Prop} (L : Grid E)

def cost := ∑ j, ∑ i, (Fintype.card (L.T j i) - 1)

def Minimal (L : Grid E) (testGate : Op (X × X) → Prop) : Prop :=
  L.Ready testGate ∧ ∀ M : Grid E, M.Ready testGate → L.cost ≤ M.cost

variable {L}

theorem Ready.minimal (h : L.Ready testGate) :
    ∃ M : Grid E, M.Minimal testGate := by
  let p := fun n : ℕ => ∃ M : Grid E, M.Ready testGate ∧ M.cost = n
  have hp : ∃ n, p n := ⟨L.cost,L,h,rfl⟩
  obtain ⟨M,hm,he⟩ := Nat.find_spec hp
  refine ⟨M,hm,fun U hu => ?_⟩
  rw [he]
  exact Nat.find_min' hp ⟨U,hu,rfl⟩

variable {I A B : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]

omit [Fintype I] [DecidableEq I] [Nonempty A] [Nonempty B] [∀ i, Nonempty (T i)] in
theorem dimension (i : I) (W : Matrix (T i) (A × B) ℂ)
    (h : Wᴴ * W = 1) (g : W * Wᴴ = 1) :
    Fintype.card (T i) = Fintype.card A * Fintype.card B := by
  have he := Matrix.trace_mul_comm W Wᴴ
  rw [h,g,Matrix.trace_one,Matrix.trace_one,Fintype.card_prod] at he
  exact Nat.cast_injective (R := ℂ) he

omit [DecidableEq A] [DecidableEq B] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] in
theorem change_cost (i : I) (h : Fintype.card (T i) = Fintype.card A * Fintype.card B) :
    (∑ k, (Fintype.card (children T i A B k) - 1)) +
      (Fintype.card A - 1) * (Fintype.card B - 1) =
    ∑ k, (Fintype.card (T k) - 1) := by
  let f := fun k => Fintype.card (T k) - 1
  have he : (∑ k, f k) = f i + ∑ k : ({i}ᶜ : Finset I), f k.1 := by
    rw [← Finset.sum_subtype _ (fun k => Iff.rfl) f,← Finset.sum_singleton (f := f) i,
      Finset.sum_add_sum_compl]
  have hx (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      (a - 1) + (b - 1) + (a - 1) * (b - 1) = a * b - 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ]
    omega
  change _ = ∑ k, f k
  rw [he,Fintype.sum_option,Fintype.sum_option]
  change (Fintype.card A - 1) + ((Fintype.card B - 1) + ∑ k : ({i}ᶜ : Finset I), f k.1) + _ =
      Fintype.card (T i) - 1 + _
  rw [h,← hx _ _ Fintype.card_pos Fintype.card_pos]
  ac_rfl

end Slot.Grid

end Holant.Pauli

