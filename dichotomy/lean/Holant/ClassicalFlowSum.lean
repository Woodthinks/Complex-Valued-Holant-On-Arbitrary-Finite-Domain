import Holant.ClassicalFlowValue

/-!
# A stationary positive flow on local branch occurrences
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Kronecker Classical ComplexOrder MatrixOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}


variable [∀ p, DecidableEq (B p)]

omit [∀ p, DecidableEq (B p)] in
theorem branch_nonneg (v : V) (a : W.LabelsAt v) : 0 ≤ W.branchCharge v a :=
  div_nonneg (Flow.nonneg _) (Flow.nonneg _)

omit [∀ p, DecidableEq (B p)] in
theorem raw_live (v : V) (a : W.LabelsAt v) :
    Conditional.project (W.E v) (N.ket v) a ≠ 0 ↔ W.ketAt N.ket v a ≠ 0 := by
  rw [← Slot.Array.restore (W.grids v)]
  constructor
  · exact fun h he => h (by rw [show Slot.Array.localKet (W.grids v) (N.ket v) a = 0 from he,
      Matrix.mulVec_zero])
  intro h he
  have hv := congrArg (fun x => (Slot.Array.chart (W.grids v) a)ᴴ *ᵥ x) he
  have hi : (Slot.Array.chart (W.grids v) a)ᴴ * Slot.Array.chart (W.grids v) a = 1 :=
    (Slot.Array.grid (W.grids v)).iso a
  rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec,Matrix.mulVec_zero] at hv
  exact h hv

omit [∀ p, DecidableEq (B p)] in
theorem branch_pos (v : V) (a : W.LabelsAt v) (ha : W.ketAt N.ket v a ≠ 0) :
    0 < W.branchCharge v a :=
  div_pos (Flow.positive ((raw_live v a).mpr ha)) (Flow.positive (N.live v))

omit [∀ p, DecidableEq (B p)] in
theorem branch_zero (v : V) (a : W.LabelsAt v) (ha : W.ketAt N.ket v a = 0) :
    W.branchCharge v a = 0 := by
  have hh := not_ne_iff.mp (mt (raw_live v a).mp (not_ne_iff.mpr ha))
  rw [branchCharge,hh,Flow.mass,dotProduct_zero,zero_div]

theorem branch_sum (F : W.Point → ℂ) :
    ∑ v, ∑ a : W.LabelsAt v, W.branchCharge v a * (∑ i, F (W.point v a i)) =
      ∑ x : W.Point, W.charge x * F x := by
  conv_rhs => rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fintype.sum_sigma,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [branch_formula,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]
  rfl

theorem branch_stationary (F : W.Point → ℂ) :
    ∑ v, ∑ a : W.LabelsAt v, W.branchCharge v a * (∑ i, F (W.point v a i)) =
    ∑ v, ∑ a : W.LabelsAt v, W.branchCharge v a * (∑ i, F (W.peer (W.point v a i))) := by
  rw [branch_sum,branch_sum (fun x => F (W.peer x))]
  rw [← Equiv.sum_comp W.flipPoints (fun x => W.charge x * F x)]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (· * F (W.peer x)) (balance x)

end Sites.Selection

end Holant.Pauli

