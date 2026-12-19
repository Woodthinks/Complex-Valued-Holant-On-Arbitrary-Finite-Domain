import Holant.MachineScanScore

/-! A strict cost decrease is detected by one nonzero count. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace Holant.Pauli.Slot.Grid.Score
open Matrix Channel Conditional Change
open scoped Kronecker Classical

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X} (L : Grid E)
  (i j : L.I)


theorem pos (hne : i ≠ j) : count L i j ≠ 0 ↔
    ∃ a, 1 < Fintype.card (L.T a i) ∧ 1 < Fintype.card (L.T a j) := by
  constructor
  · intro h
    by_contra u
    apply h
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
    apply ite_eq_right
    rintro ⟨p,q⟩
    exact u ⟨a,Fintype.one_lt_card_iff_nontrivial.mpr ⟨_,_,p⟩,
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨_,_,q⟩⟩
  rintro ⟨a,x,y⟩
  obtain ⟨p,q,hpq⟩ := Fintype.one_lt_card_iff.mp x
  obtain ⟨r,s,hrs⟩ := Fintype.one_lt_card_iff.mp y
  let z : Config (L.T a) := fun _ => Classical.choice inferInstance
  let f := Function.update (Function.update z j r) i p
  let g := Function.update (Function.update z j s) i q
  apply Nat.ne_of_gt
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨a,Finset.mem_univ _,?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨(f,g),Finset.mem_univ _,?_⟩
  simp [f,g,hpq,hrs,hne.symm]

variable {L i}

theorem drop (u : Cut L i) :
    u.nextGrid.cost < L.cost ↔ count u.nextGrid none (some none) ≠ 0 := by
  refine Iff.trans ?_ (pos u.nextGrid none (some none) (by exact nofun)).symm
  change _ ↔ ∃ a, 1 < Fintype.card (u.A a) ∧ 1 < Fintype.card (u.B a)
  have c := u.cost_balance
  constructor
  · intro t
    by_contra z
    have x : ∑ a, (Fintype.card (u.A a) - 1) * (Fintype.card (u.B a) - 1) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases g : 1 < Fintype.card (u.A a)
      · rw [Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => z ⟨a,g,h⟩)),mul_zero]
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt g),zero_mul]
    omega
  rintro ⟨a,h₁,h₂⟩
  have q : 0 < ∑ a, (Fintype.card (u.A a) - 1) * (Fintype.card (u.B a) - 1) :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨a,Finset.mem_univ _,Nat.mul_pos (Nat.sub_pos_of_lt h₁) (Nat.sub_pos_of_lt h₂)⟩
  omega

theorem reading (u : Cut L i) (h : Sectors E) :
    trace (L.gate ∅) - trace (u.nextGrid.gate {none}) -
      trace (u.nextGrid.gate {none} * L.gate {i}) + trace (L.gate {i}) =
      (count u.nextGrid none (some none) : ℂ) := by
  have same : L.gate ∅ = u.nextGrid.gate ∅ := L.empty.trans u.nextGrid.empty.symm
  erw [same,← u.joined,paired (L := u.nextGrid) h none (some none) (by exact nofun)]
  exact identity u.nextGrid none (some none)

end Holant.Pauli.Slot.Grid.Score
