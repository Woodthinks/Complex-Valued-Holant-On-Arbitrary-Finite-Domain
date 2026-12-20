import Holant.ResidueTerminalPhysicalNativeGauge

/-! The native row gauge on retained positions uses the physical row
frame itself. The same integral unit factors are kept for every slot. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

/-- Keep the integral slot units used by the native row decomposition,
including their identity values on every retained slot. -/
theorem native_row_physical_gauge_retained
    (v : Fin G.vertices) (a : Occupied W f v) :
    ∃ (c : ℂ) (H : ∀ p : (W).Positions v,Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ),
      c ≠ 0 ∧
      (fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) =
        c • (Change.kron H *ᵥ (W).ketAt f v a.val) ∧
      ∃ h : ∀ p : (W).Positions v,(W).Row v a.val p → n.place.Aˣ,
        (∀ p,H p = Matrix.diagonal (fun z => n.place.A.subtype (h p z).val) *
          (rowFrame n.placement.slots v a.val p).val) ∧
        (∀ p ∈ (W).retainedAt f v a.val, ∀ z,h p z = 1) ∧
        (∀ p ∈ (W).retainedAt f v a.val,H p = (rowFrame n.placement.slots v a.val p).val) := by
  obtain ⟨c,h,native,retained⟩ := book.native_slot_factors v a
  let κ := (book.table v).κ a
  have κLive : κ ≠ 0 := (book.table v).phase_ne_zero a
  let U (p : (W).Positions v) := (rowFrame n.placement.slots v a.val p).val
  let V (p : (W).Positions v) : Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ :=
    Matrix.diagonal (fun z => n.place.A.subtype (h p z).val)
  have rows : Change.kron U *ᵥ (W).ketAt f v a.val = κ • (book.table v).g a := by
    funext z
    change ket n.placement.slots f v a.val z = κ * (book.table v).g a z
    exact (book.table v).form a z
  have nativeEq : (fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) =
      n.place.A.subtype c.val • (Change.kron V *ᵥ (book.table v).g a) := by
    funext z
    rw [native z]
    simp [V,Channel.Filtration.Positive.kron_diagonal,Matrix.mulVec_diagonal,
      Pi.smul_apply,smul_eq_mul,mul_assoc]
  have cLive : n.place.A.subtype c.val ≠ 0 := by
    intro zero
    have : c.val = 0 := n.place.A.subtype_injective (zero.trans (map_zero n.place.A.subtype).symm)
    exact (Units.ne_zero c) this
  refine ⟨n.place.A.subtype c.val * κ⁻¹,fun p => V p * U p,
    mul_ne_zero cLive (inv_ne_zero κLive),?_,h,fun p => rfl,retained,?_⟩
  · rw [nativeEq,← Change.kron_mul,← Matrix.mulVec_mulVec,rows,Matrix.mulVec_smul,
      smul_smul]
    congr 1
    field_simp [κLive]
  · intro p keep
    have diag : V p = 1 := by
      ext x y
      simp [V,Matrix.one_apply,Matrix.diagonal_apply,retained p keep]
    simp [diag,U]

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
