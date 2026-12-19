import Holant.ChannelFlagGaugedMenu
import Holant.ScalarBookRephase
import Holant.ScalarToralShift

/-! The same finite coefficient palette applies after a block phase change
and a paired diagonal gauge. Its entries still read in the original
calibrated slot frames. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Channel Pauli Cook.Directed Channel.Filtration Descent
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed PhaseFlow
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M)

theorem gauged_unitPalette (a : BlockAngles (s := s))
    (t t' : ∀ u, Local.Directions (s.r.localDirections u)) (w : W)
    (φ : s.Selection.LabelsAt w → ℝ)
    (hket : ∀ j,s.Selection.ketAt (s.r.updated s.adjusted t') w j =
      angleUnit (φ j) • s.Selection.ketAt (s.r.updated s.adjusted t) w j)
    {L : Set ℂ} (hL : L.Finite) {degrees : Finset ℂ}
    (book : Book P.slots (s.r.updated s.adjusted t) L w)
    (g : Occupied s.Selection (s.r.updated s.adjusted t) w → PhaseFlow.Unit v)
    (hg : ∀ j x, (g j).read = angleUnit
      (Physical.angleExponent pin (P.plan.sectorAngle a) w (P.viewed.word w j.val x) + φ j.val) * book.κ j)
    (hlist : PhaseFlow.Local.Listed (degrees : Set ℂ) (fun i j => j.val i) g) :
    Local.UnitPalette v (Local.coefficientPalette degrees hL.toFinset) (s.r.labelsAt pin w)
      (P.gaugedTable (some a) t' w) := by
  let R := s.Selection
  let B := P.viewed
  have hJ (i : I w) : Nonempty (R.J ⟨w,i⟩) := by
    rcases isEmpty_or_nonempty (R.J ⟨w,i⟩) with hJ|hJ
    · let _ := hJ
      have hsum : (∑ j, R.E w i j) = 0 := by simp
      rw [(R.item ⟨w,i⟩).panel.total] at hsum
      exact (d.sites.active_ne ⟨w,i⟩ hsum).elim
    · exact hJ
  let label (i : I w) (x : D) : R.J ⟨w,i⟩ :=
    if hx : ∃ j, B.loc ⟨w,i⟩ j = x then hx.choose.1 else @Classical.arbitrary _ (hJ i)
  have hread (a : R.LabelsAt w) (x : Change.Config (R.Row w a)) (i : I w) :
      label i (B.word w a x i) = a i := by
    have hl : ∃ j, B.loc ⟨w,i⟩ j = B.word w a x i :=
      ⟨⟨a i, Slot.Array.group (R.grids w) a x i⟩,rfl⟩
    dsimp only [label]
    rw [dite_eq_left hl]
    exact congrArg Sigma.fst ((B.loc ⟨w,i⟩).injective hl.choose_spec)
  apply Local.UnitPalette.of_characters label hlist
  intro x hx
  have hs : P.table t' w x ≠ 0 := right_ne_zero_of_mul (P.gaugedTable_entry a t' w x ▸ hx)
  obtain ⟨j,y,rfl⟩ := B.covered d.aligned (s.r.coordinatesAt s.adjusted t') w x hs
  have hread' : P.table t' w (B.word w j y) = Plan.Viewed.ket P.slots (s.r.updated s.adjusted t') w j y :=
    B.word_all s.adjusted t' w j y
  have ht : R.ketAt (s.r.updated s.adjusted t) w j ≠ 0 := by
    intro hz
    exact hs (by rw [hread',Plan.Viewed.ket,hket,hz,smul_zero,Matrix.mulVec_zero]; rfl)
  let j₀ : Occupied R (s.r.updated s.adjusted t) w := ⟨j,ht⟩
  refine ⟨j₀,book.g j₀ y,hL.mem_toFinset.mpr (book.listed j₀ y),hread j y,?_⟩
  rw [P.gaugedTable_entry,hread',Plan.Viewed.ket,hket,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,hg]
  have e := book.form j₀ y
  change (Change.CutProfile.productFrame (rowFrame P.slots w j) *ᵥ
    R.ketAt (s.r.updated s.adjusted t) w j) y = _ at e
  rw [e,Channel.Saturation.angle_add]
  ac_rfl

end Holant.Many.Restart.EmpiricalScan.Placed
