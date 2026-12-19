import Holant.ClassicalGridCost

/-!
# Removing positions of dimension one

A slot that is trivial in every label can be removed simultaneously
without changing any other exchange. The remaining positions are
bounded by the total cost of a grid, independently of the sequence
of control refinements elsewhere.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open Change Conditional Replay

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X}
  {testGate : Op (X × X) → Prop} (L : Grid E)

def useful (i : L.I) := ∃ j, 1 < Fintype.card (L.T j i)

abbrev Small := {i : L.I // L.useful i}

omit [Fintype J] in
theorem redundant {i : L.I} (hi : ¬ L.useful i) (j : J) :
    Subsingleton (L.T j i) :=
  Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp fun g => hi ⟨j,g⟩)

def restrict (j : J) : Config (L.T j) ≃ Config (fun i : L.Small => L.T j i.1) where
  toFun x i := x i.1
  invFun x i := if hi : L.useful i then x ⟨i,hi⟩ else Classical.arbitrary _
  left_inv x := by
    funext i
    dsimp only
    split
    · rfl
    exact (L.redundant (by assumption) j).elim _ _
  right_inv x := by
    funext i
    simp only [dite_eq_left i.property]

def trim : Grid E where
  I := L.Small
  T j i := L.T j i.1
  V j := (L.V j).submatrix id (L.restrict j).symm
  iso j := by
    rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      L.iso,Matrix.submatrix_one_equiv]
  supp j := by
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,L.supp]

theorem trim_gate (i : L.Small) : L.trim.gate {i} = L.gate {i.1} := by
  unfold Grid.gate
  refine Finset.sum_congr rfl fun j _ => ?_
  let e := L.restrict j
  apply Slot.change _ e.symm _ _
  intro x
  apply (e.prodCongr e).injective
  have he (p : Config (L.T j) × Config (L.T j)) :
      (e.prodCongr e) (swap (L.T j) {i.1} p) =
      swap (fun z : L.Small => L.T j z.1) {i} ((e.prodCongr e) p) := by
    refine Prod.ext ?_ ?_ <;> funext z <;>
      simp [e,restrict,swap,Prod.map] <;>
      exact if_congr Subtype.ext_iff.symm rfl rfl
  rw [he]
  change (e.prodCongr e) ((e.prodCongr e).symm _) =
    swap _ _ ((e.prodCongr e) ((e.prodCongr e).symm x))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem trim_cost : L.trim.cost = L.cost := by
  unfold cost
  refine Finset.sum_congr rfl fun j _ => ?_
  let f := fun i => Fintype.card (L.T j i) - 1
  change ∑ i : L.Small, f i.1 = ∑ i, f i
  rw [← Fintype.sum_subtype_add_sum_subtype L.useful f]
  symm
  apply add_eq_left.mpr
  refine Finset.sum_eq_zero fun i _ => ?_
  exact tsub_eq_zero_iff_le.mpr (Fintype.card_le_one_iff_subsingleton.mpr (L.redundant i.2 j))

theorem trim_bound : Fintype.card L.trim.I ≤ L.cost := by
  rw [← L.trim_cost,cost,Finset.sum_comm]
  have hh : Fintype.card L.trim.I = ∑ _ : L.trim.I, 1 := by simp
  rw [hh]
  refine Finset.sum_le_sum fun i _ => ?_
  change L.Small at i
  obtain ⟨j,hj⟩ := i.2
  exact le_trans (show 1 ≤ Fintype.card (L.T j i.1) - 1 by omega)
    (Finset.single_le_sum (f := fun k => Fintype.card (L.T k i.1) - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem minimal_trim (h : L.Minimal testGate) : L.trim.Minimal testGate := by
  refine ⟨fun i => (congrArg testGate (L.trim_gate i).symm).mp (h.1 _),fun M hM => ?_⟩
  rw [L.trim_cost]
  exact h.2 M hM

end Slot.Grid

end Holant.Pauli

