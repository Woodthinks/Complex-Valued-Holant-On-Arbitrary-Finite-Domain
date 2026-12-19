import Holant.ScalarGaugedPalette
import Holant.ScalarPhaseDirections
import Holant.ScalarNullary

/-! Turn the global phase factorization into a toral correction and a
paired coordinate change. The exact same local atlas and period apply to
the resulting finite unit palette. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Finset Channel Pauli Cook.Directed Channel.Filtration Descent
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed PhaseFlow Pauli.Display
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M) {p : ℕ} [CharP k p]

theorem gauged_phase_palette_with_scale (hp : p.Prime) (hv : v.Rational p)
    (t : ∀ u,Local.Directions (s.r.localDirections u))
    (hnull : ∀ u,IsEmpty (I u) → s.r.updated s.adjusted t u = 1)
    {n : ℕ} (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n)
    {L : Set ℂ} (hL : L.Finite) (huL : v.Avoids L)
    (book : ∀ w,Book P.slots (s.r.updated s.adjusted t) L w)
    (hfactor : (P.viewed.branchNetwork (s.r.updated s.adjusted t)).Factor
      (fun e => s.Selection.block s.r (headAt pin e))
      (fun x => Character.order v hp ((book x.1).κ x.2)))
    (hAvoid : v.Avoids (Plan.Viewed.localBookPalette (D := D) L b
      ((Fintype.card D + 1)^b) (Fintype.card D))) :
    ∃ (a : BlockAngles (s := s)) (t' : ∀ u,Local.Directions (s.r.localDirections u)),
      s.Selection.Period (s.r.updated s.adjusted t') n ∧
        s.Selection.BranchScale (s.r.updated s.adjusted t) (s.r.updated s.adjusted t') ∧
        ∀ w, Local.UnitPalette v
          (Plan.Viewed.bookCoefficientPalette (D := D) hL b ((Fintype.card D + 1)^b) (Fintype.card D))
          (s.r.labelsAt pin w) (P.gaugedTable (some a) t' w) ∧
          ∃ g : Occupied s.Selection (s.r.updated s.adjusted t) w → PhaseFlow.Unit v,
            ∀ j x, P.gaugedTable (some a) t' w (P.viewed.word w j.val x) =
              (g j).read * (book w).g j x := by
  let f := s.r.updated s.adjusted t
  let B := P.viewed
  let net := B.branchNetwork f
  obtain ⟨z,a,c,hz,hu⟩ := hfactor.units_of_order hp hv (fun x => (book x.1).phase x.2)
    (fun e _ he T => s.r.blockSpace_ratLinear (s.Selection.item (headAt pin e)) he T)
  obtain ⟨u,α,hα,ha⟩ := B.phase_directions (f := f) z hz c
  let φ (w : W) (j : s.Selection.LabelsAt w) := ∑ i,α ⟨w,i⟩ (j i)
  let hket := ket_add_block_phase s.adjusted t hα
  have hnew := (block_phase_scale s.adjusted t hα).period hperiod
  refine ⟨a,t+u,hnew,block_phase_scale s.adjusted t hα,fun w => ?_⟩
  let κ (j : Occupied s.Selection f w) := (book w).κ j
  let phase (j : Occupied s.Selection f w) := angleUnit (net.pull false z ⟨w,j⟩ +
    ((if Nonempty (I w) then c w else 0) + (net.pull false a ⟨w,j⟩ - net.pull true a ⟨w,j⟩))) * κ j
  have hphase (j : Occupied s.Selection f w) : Local.UnitPhase v (phase j) := by
    rcases isEmpty_or_nonempty (I w) with hI|hI
    · let _ := hI
      have he (side : Bool) (y : ∀ e,s.Selection.J (headAt pin e) → ℝ) :
          net.pull side y ⟨w,j⟩ = 0 := by rw [B.pull_incidenceAngle]; simp
      have hx : phase j = κ j := by simp [phase,he,not_nonempty_iff.mpr hI,angleUnit]
      have e := ket_nullary_one (N := d.sites) P.slots f w hI (hnull w hI) j.val
      let x : Change.Config (s.Selection.Row w j.val) := fun i => isEmptyElim i.1
      have hprod : κ j * (book w).g j x = 1 := ((book w).form j x).symm.trans (congrFun e x)
      have hne := right_ne_zero_of_mul (hprod.trans_ne one_ne_zero)
      have hm := congrArg v.A.valuation hprod
      rw [map_mul,huL _ ((book w).listed j x) hne,mul_one,map_one] at hm
      exact hx.symm ▸ ⟨(book w).phase j,hm⟩
    · simpa only [phase,ite_eq_left hI] using hu (Sigma.mk w j)
  let g (j : Occupied s.Selection f w) : PhaseFlow.Unit v := toUnit (hphase j)
  have hg (j : Occupied s.Selection f w) (x : Change.Config (s.Selection.Row w j.val)) :
      (g j).read = angleUnit (Physical.angleExponent pin (P.plan.sectorAngle a) w
        (B.word w j.val x) + φ w j.val) * κ j := by
    change phase j = _
    rw [B.exponent_pull a w j x]
    change phase j = angleUnit ((net.pull false a ⟨w,j⟩ - net.pull true a ⟨w,j⟩) + φ w j.val) * κ j
    rw [show φ w j.val = _ from ha w j]
    unfold phase
    ac_rfl
  let l (i : I w) (j : s.Selection.J ⟨w,i⟩) :=
    (if (pin ⟨w,i⟩).2 then -B.incidenceAngle a ⟨w,i⟩ j else B.incidenceAngle a ⟨w,i⟩ j) + α ⟨w,i⟩ j
  let θ (i : I w) (j : s.Selection.J ⟨w,i⟩) := circlePhase (angleUnit_star (l i j))
  let localPalette := Plan.Viewed.localBookPalette (D := D) L b ((Fintype.card D+1)^b) (Fintype.card D)
  have hlisted : PhaseFlow.Local.Listed localPalette (fun i j => j.val i) g := by
    apply B.rephased_book_locally_listed d.valid s.w s.z t s.full s.corrects s.complete w (book w)
      (s.arity w) le_rfl (Plan.Viewed.occupied_card_le f w (s.arity w) le_rfl)
      v hAvoid g 0 θ
    intro j
    apply PhaseFlow.Unit.read_injective trivialPlace
    let x : Change.Config (s.Selection.Row w j.val) := Classical.arbitrary _
    rw [circleInclusion_read,hg j x,PhaseFlow.Unit.read_add,PhaseFlow.Unit.read_add,
      PhaseFlow.Unit.read_zero,one_mul,PhaseFlow.Unit.read_sum,circlePhase_read]
    apply congrArg (· * κ j)
    change angleUnit _ = ∏ i,angleUnit (l i (j.val i))
    rw [← Channel.Saturation.angle_sum]
    apply congrArg angleUnit
    rw [Physical.angleExponent,show φ w j.val = ∑ i,α ⟨w,i⟩ (j.val i) from rfl,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [l,B.sectorAngle_word,incidenceAngle]
  have hf := Plan.Viewed.finite_localBookPalette (D := D) hL b ((Fintype.card D+1)^b) (Fintype.card D)
  refine ⟨?_,g,fun j x => ?_⟩
  · apply P.gauged_unitPalette a t (t+u) w (φ w) (hket w) hL (book w) g hg
    rw [Set.Finite.coe_toFinset]
    exact hlisted
  rw [P.gaugedTable_entry,table,P.viewed.word_all s.adjusted (t+u) w j.val x,Plan.Viewed.ket,hket,
    Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,hg j x,angle_add]
  have e := (book w).form j x
  change (Change.CutProfile.productFrame (rowFrame P.slots w j.val) *ᵥ s.Selection.ketAt f w j.val) x =
      κ j * (book w).g j x at e
  rw [e]
  ring

theorem gauged_phase_palette (hp : p.Prime) (hv : v.Rational p)
    (t : ∀ u,Local.Directions (s.r.localDirections u))
    (hnull : ∀ u,IsEmpty (I u) → s.r.updated s.adjusted t u = 1)
    {n : ℕ} (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n)
    {L : Set ℂ} (hL : L.Finite) (huL : v.Avoids L)
    (book : ∀ w,Book P.slots (s.r.updated s.adjusted t) L w)
    (hfactor : (P.viewed.branchNetwork (s.r.updated s.adjusted t)).Factor
      (fun e => s.Selection.block s.r (headAt pin e))
      (fun x => Character.order v hp ((book x.1).κ x.2)))
    (hAvoid : v.Avoids (Plan.Viewed.localBookPalette (D := D) L b
      ((Fintype.card D + 1)^b) (Fintype.card D))) :
    ∃ (a : BlockAngles (s := s)) (t' : ∀ u,Local.Directions (s.r.localDirections u)),
      s.Selection.Period (s.r.updated s.adjusted t') n ∧
        ∀ w, Local.UnitPalette v
          (Plan.Viewed.bookCoefficientPalette (D := D) hL b ((Fintype.card D + 1)^b) (Fintype.card D))
          (s.r.labelsAt pin w) (P.gaugedTable (some a) t' w) := by
  obtain ⟨a,t',period,_,palette⟩ := P.gauged_phase_palette_with_scale hp hv t hnull hperiod hL huL
    book hfactor hAvoid
  exact ⟨a,t',period,fun w => (palette w).1⟩

end Holant.Many.Restart.EmpiricalScan.Placed
