import Holant.ResidueTerminalBookBond
import Holant.MachineRouteBridgeGauge
import Holant.ResidueTerminalBookBondInvertible
import Holant.MachineRouteWeightedPair

/-! The actual native bond slice is obtained from the book slice by
invertible weights on each end and one invertible spectator scalar. -/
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

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

/-- The integral native row is a nonzero scalar and independent slot
gauges applied to the original physical row. -/
theorem native_row_physical_gauge :
    ∃ (c : ℂ) (H : ∀ p : (W).Positions v,Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ),
      c ≠ 0 ∧
      (fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) =
        c • (Change.kron H *ᵥ (W).ketAt f v a.val) ∧
      ∃ h : ∀ p : (W).Positions v,(W).Row v a.val p → n.place.Aˣ,
        ∀ p,H p = Matrix.diagonal (fun z => n.place.A.subtype (h p z).val) *
          (rowFrame n.placement.slots v a.val p).val := by
  obtain ⟨c,h,native,_⟩ := book.native_slot_factors v a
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
    exact (Units.ne_zero c) (n.place.A.subtype_injective (zero.trans (map_zero n.place.A.subtype).symm))
  refine ⟨n.place.A.subtype c.val * κ⁻¹,fun p => V p * U p,
    mul_ne_zero cLive (inv_ne_zero κLive),?_,h,fun p => rfl⟩
  rw [nativeEq,← Change.kron_mul,← Matrix.mulVec_mulVec,rows,Matrix.mulVec_smul,
    smul_smul]
  congr 1
  field_simp [κLive]

/-- The physical row gauge has an explicit inverse at each slot. -/
theorem native_row_gauge_inverse
    (H : ∀ p : (W).Positions v,Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ)
    (h : ∀ p : (W).Positions v,(W).Row v a.val p → n.place.Aˣ)
    (factor : ∀ p,H p = Matrix.diagonal (fun z => n.place.A.subtype (h p z).val) *
      (rowFrame n.placement.slots v a.val p).val) :
    ∃ Hback : ∀ p : (W).Positions v,Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ,
      ∀ p,H p * Hback p = 1 ∧ Hback p * H p = 1 := by
  let u (p : (W).Positions v) (z : (W).Row v a.val p) : ℂˣ :=
    Units.map n.place.A.subtype (h p z)
  let back (p : (W).Positions v) : Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ :=
    (rowFrame n.placement.slots v a.val p).valᴴ *
      Matrix.diagonal (fun z => ((u p z)⁻¹ : ℂˣ).val)
  refine ⟨back,?_⟩
  intro p
  have diag := Oracle.Transfer.diagonal_units_inverse (u p)
  have left : (rowFrame n.placement.slots v a.val p).valᴴ *
      (rowFrame n.placement.slots v a.val p).val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (rowFrame n.placement.slots v a.val p).property
  have right : (rowFrame n.placement.slots v a.val p).val *
      (rowFrame n.placement.slots v a.val p).valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (rowFrame n.placement.slots v a.val p).property
  constructor
  · rw [factor p]
    change (Matrix.diagonal (fun z => (u p z).val) * _) * (_ * _) = 1
    calc
      _ = Matrix.diagonal (fun z => (u p z).val) *
          ((rowFrame n.placement.slots v a.val p).val *
            (rowFrame n.placement.slots v a.val p).valᴴ) *
          Matrix.diagonal (fun z => ((u p z)⁻¹ : ℂˣ).val) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [right,Matrix.mul_one,diag.2]
  · rw [factor p]
    change (_ * Matrix.diagonal (fun z => ((u p z)⁻¹ : ℂˣ).val)) *
      (Matrix.diagonal (fun z => (u p z).val) * _) = 1
    calc
      _ = (rowFrame n.placement.slots v a.val p).valᴴ *
          (Matrix.diagonal (fun z => ((u p z)⁻¹ : ℂˣ).val) *
            Matrix.diagonal (fun z => (u p z).val)) *
          (rowFrame n.placement.slots v a.val p).val := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [diag.1,Matrix.mul_one,left]

set_option maxHeartbeats 1100000 in
/-- Every nonzero native physical slice is the same physical bond matrix
in the row's fixed source and target gauges. -/
theorem native_bond_slice_projective {scale : ℂ} (scaleLive : scale ≠ 0)
    (Q : Change.Paired (scale • (W).ketAt f v a.val) i j) :
    ∃ (H : ∀ p : (W).Positions v,Matrix ((W).Row v a.val p) ((W).Row v a.val p) ℂ),
      (∃ c : ℂ,c ≠ 0 ∧
        (fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) =
          c • (Change.kron H *ᵥ (W).ketAt f v a.val)) ∧
      (∃ h : ∀ p : (W).Positions v,(W).Row v a.val p → n.place.Aˣ,
        ∀ p,H p = Matrix.diagonal (fun z => n.place.A.subtype (h p z).val) *
          (rowFrame n.placement.slots v a.val p).val) ∧
      ∀ z : PairRest (D := (W).Row v a.val) i j,
        readPairColumn i j different
          (fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) z ≠ 0 →
        ∃ c : ℂ,c ≠ 0 ∧
          readPairColumn i j different
            (fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) z =
              c • (H i * Q.W * (H j)ᵀ) := by
  obtain ⟨c,H,hc,shape,factors⟩ := book.native_row_physical_gauge v a
  have pairLive : Q.W ≠ 0 := by
    intro zero
    have h := Q.inv
    rw [zero] at h
    exact not_isUnit_zero h
  obtain ⟨u,w,huw⟩ : ∃ u w,Q.W u w ≠ 0 := by
    by_contra no
    apply pairLive
    ext u w
    exact not_not.mp (fun nz => no ⟨u,w,nz⟩)
  let base : Config ((W).Row v a.val) :=
    (pairWord (D := (W).Row v a.val) i j different).symm ((u,w),Classical.arbitrary _)
  have basePair : base i = u ∧ base j = w := by
    obtain ⟨a,b,_⟩ := pairWord_coordinates (D := (W).Row v a.val) i j different u w (Classical.arbitrary _)
    exact ⟨a,b⟩
  have cut : ∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
      (scale • (W).ketAt f v a.val) x * Q.W (y i) (y j) =
        (scale • (W).ketAt f v a.val) y * Q.W (x i) (x j) := by
    intro x y same
    rw [Q.value x,Q.value y]
    have rest : (Pauli.Change.Bundle.view ((W).Row v a.val) ({i,j}ᶜ)).read x =
        (Pauli.Change.Bundle.view ((W).Row v a.val) ({i,j}ᶜ)).read y := by
      funext k
      have ne : k.val ≠ i ∧ k.val ≠ j := by simpa using k.property
      exact same k.val ne.1 ne.2
    rw [rest]
    ring
  have shape' : ∃ c' : ℂ,
      (fun z => complexify n.place n.actualPrimal v ((B).word v a.val z)) =
        c' • (Change.kron H *ᵥ (scale • (W).ketAt f v a.val)) := by
    refine ⟨c * scale⁻¹,?_⟩
    rw [Matrix.mulVec_smul,smul_smul,show c * scale⁻¹ * scale = c by field_simp [scaleLive]]
    exact shape
  refine ⟨H,⟨c,hc,shape⟩,factors,?_⟩
  intro z live
  exact selectedPairColumn_projective i j different H (scale • (W).ketAt f v a.val) _ Q.W base
    (by simpa [basePair.1,basePair.2] using huw) cut shape' z live

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
