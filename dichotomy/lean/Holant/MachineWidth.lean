import Holant.MachineFamily

/-! Computing the exact alphabet capacity and the retry budget. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Catalogued
open Encoding Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} {n : X → ℕ}
variable (h : Catalogued enc S d)
include h

theorem letterCount {i : ∀ x, (S x).I} (hi : Tape enc (fun x => (S x).name) i) :
    Counts enc (fun x => Fintype.card ((S x).D (i x))) := by
  apply ((h.letters hi).dedup (fun _ => Schema.distinct _ _)).count.cong
  intro x
  have e : ((S x).L.values (i x)).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr ((S x).L.full _ v))
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup,e,Finset.card_univ]

theorem capacity_le (m : ℕ) :
    Tests enc (fun x => Learning.capacity (S x).D ≤ m) := by
  have z := h.all (p := fun x i => Fintype.card ((S x).D i) ≤ m)
    (fun r _ hr hi => ((h.read r hr).letterCount hi).le (.const _ m))
  exact z.iff (fun _ => by simp [Learning.capacity,Finset.sup_le_iff])

theorem capacity : Counts enc (fun x => Learning.capacity (S x).D) := by
  have lt (x : X) : Learning.capacity (S x).D < d+1 := by
    apply Nat.lt_succ_of_le
    exact Finset.sup_le (fun i _ => (S x).letters_le (h.narrow x) i)
  let k := fun x => (⟨_,lt x⟩ : Fin (d+1))
  have a : Tests enc k := by
    apply Known.finite
    intro i
    by_cases p : i.val = 0
    · apply (h.capacity_le 0).iff
      intro x
      simp [k,Fin.ext_iff,p]
    · apply ((h.capacity_le i.val).and (h.capacity_le (i.val-1)).not).iff
      intro x
      rw [Fin.ext_iff]
      dsimp only [k]
      omega
  exact a.number Fin.val

theorem allowance (hn : Counts enc n) :
    Counts enc (fun x => Learning.allowance (S x).D (n x)) :=
  (hn.mul ((h.entries.card.mul (h.capacity.mul h.capacity)).add (.const _ 1))).add (.const _ 1)

theorem fuel (m : ℕ) : Counts enc (fun x => Learning.fuel (S x).D m) :=
  (h.entries.card.mul (.const _ ((m+1)*(m+1)))).add (.const _ 2)

end Holant.Oracle.Catalogued
