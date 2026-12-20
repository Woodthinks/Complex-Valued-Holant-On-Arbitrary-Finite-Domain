import Holant.ClassicalUniformPrefixConditioned
import Holant.ClassicalLiftSimple

/-! The occupied ket is normalized separately at each label. This
changes the raw positive experiment by a positive real multiple. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly History Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (initial : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)


omit [DecidableEq D] [Nonempty D] in
theorem conditioned_scaled_branch (a : selection.LabelsAt v)
    {j : selection.Positions v} {κ : ℂ} (ready : Ready (κ • selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) :
    let grid := Slot.Array.grid (selection.grids v)
    let U := selection.localChart v a
    ∃ c : ℝ, 0 < c ∧ Slot.Spread.triple (grid.gate {j}) (grid.gate window.s) (grid.gate {window.i})
        (family (selection.E v) a) (selection.conditionedKet v f a) =
      (c : ℂ) • present (joint (Slot.chart U j) (Slot.Spread.rightView U window.s))
        (Slot.chart U window.i) window.density := by
  let r := Complex.normSq κ
  have hr : 0 < r := Complex.normSq_pos.mpr fun zero => ready_live ready (by rw [zero,zero_smul])
  let m := Fintype.card ((selection.Row v a j × Slice (selection.Row v a) window.s) × selection.Row v a window.i)
  refine ⟨r⁻¹ * m,mul_pos (inv_pos.mpr hr) (Nat.cast_pos.mpr Fintype.card_pos),?_⟩
  let u := selection.ketAt f v a
  have scaled : vecMulVec u (star u) = ((r : ℂ)⁻¹) • vecMulVec (κ • u) (star (κ • u)) := by
    have gram : vecMulVec (κ • u) (star (κ • u)) = (r : ℂ) • vecMulVec u (star u) := by
      ext x y
      simp only [r,← Complex.mul_conj,Matrix.vecMulVec_apply,Pi.smul_apply,Pi.star_apply,
        Matrix.smul_apply,smul_eq_mul,star_mul',Complex.star_def]
      ring
    rw [gram,inv_smul_smul₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)]
  have tripleScale {X : Type} [Fintype X] [DecidableEq X] (F G H : Op (X × X))
      (E R : Op X) (t : ℂ) : Slot.Spread.triple F G H E (t • R) = t • Slot.Spread.triple F G H E R := by
    simp only [Slot.Spread.triple,Slot.Spread.carry,Slot.Spread.middle,Slot.Spread.join,
      Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.submatrix_smul,Pi.smul_apply,left_smul]
  erw [selection.conditionedKet_chart v f a,scaled]
  erw [Slot.Spread.triple_lift (Slot.Array.grid (selection.grids v))
    (family_sectors (fun i => (selection.item ⟨v,i⟩).panel.sectors)) a]
  erw [tripleScale,expand_scalar]
  erw [Slot.Spread.Prefix.chart_transfer window (selection.localChart v a)]
  rw [smul_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]

end Holant.Pauli.Sites.Selection
