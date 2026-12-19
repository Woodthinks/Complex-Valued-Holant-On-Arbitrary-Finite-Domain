import Holant.ClassicalScanRanks
import Holant.ClassicalScanSize

/-! An arithmetic witness for splitting one physical factor.
Inclusion-exclusion counts the pairs of words which differ in both
new coordinates. It is positive precisely for a proper split. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace Holant.Pauli.Slot.Grid.Score
open Matrix Channel Conditional Change
open scoped Kronecker Classical

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X} (L : Grid E)
  (i j : L.I)


section
variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)]

omit [Fintype I] [∀ t, Fintype (T t)] [∀ t, DecidableEq (T t)] in
theorem unchanged (s : Finset I) (x : Config T × Config T) :
    swap T s x = x ↔ ∀ t ∈ s, x.1 t = x.2 t := by
  constructor
  · intro h t ht
    have a := congrArg (fun y => y.2 t) h
    simpa [swap,ht] using a
  · intro h
    ext t <;> by_cases ht : t ∈ s <;> simp [swap,ht,h t]

theorem trace_exchange (V : Matrix X (Config T) ℂ) (hv : Vᴴ * V = 1) (s : Finset I) :
    trace (exchange V s) =
      ∑ x : Config T × Config T, if (∀ t ∈ s, x.1 t = x.2 t) then (1 : ℂ) else 0 := by
  rw [exchange,expand,trace_mul_comm,← Matrix.mul_assoc,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,hv,Matrix.one_kronecker_one,Matrix.one_mul]
  simp only [Matrix.trace,diag_apply,flipGate,Matrix.of_apply,unchanged]

end

def count := ∑ a : J, ∑ x : Config (L.T a) × Config (L.T a),
  if x.1 i ≠ x.2 i ∧ x.1 j ≠ x.2 j then 1 else 0

theorem identity :
    trace (L.gate ∅) - trace (L.gate {i}) - trace (L.gate {j}) + trace (L.gate {i,j}) =
      (count L i j : ℂ) := by
  simp only [gate,count,trace_sum,trace_exchange _ (L.iso _),Nat.cast_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hi : x.1 i = x.2 i <;> by_cases hj : x.1 j = x.2 j <;> simp [hi,hj]

theorem bound (h : Sectors E) : count L i j ≤ Fintype.card X ^ 2 := by
  let b := h.basis
  let r := fun a => Fintype.card (Config (L.T a))
  have hb : ∑ a, r a ≤ Fintype.card X := by
    have t : ∑ a, r a = Fintype.card b.Index := by
      change _ = Fintype.card (Σ a, Fin (b.n a))
      simp only [r,card_slots L b,Fintype.card_sigma,Fintype.card_fin]
    rw [t,← Matrix.rank_one (R := ℂ) (n := b.Index),← b.isometry h]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)
  calc
    _ ≤ ∑ a, r a * r a := by
      refine Finset.sum_le_sum fun a _ => ?_
      calc
        _ ≤ ∑ _ : Config (L.T a) × Config (L.T a), 1 := Finset.sum_le_sum fun _ _ => by split <;> simp
        _ = _ := by simp [Fintype.card_prod,r]
    _ ≤ ∑ a, r a * Fintype.card X :=
      Finset.sum_le_sum fun a u => Nat.mul_le_mul_left _
        ((Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) u).trans hb)
    _ ≤ _ := by rw [← Finset.sum_mul,sq]; exact Nat.mul_le_mul_right _ hb

end Holant.Pauli.Slot.Grid.Score
