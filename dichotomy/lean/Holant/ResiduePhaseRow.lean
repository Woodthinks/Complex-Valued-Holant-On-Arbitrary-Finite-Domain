import Holant.ResiduePhaseTable
import Holant.ResidueTerminalPairedCoordinates
import Holant.ResidueTerminalBookSlicePhysical
import Holant.ClassicalRoutePhaseSupport
import Holant.ScalarSectorGauge

/-! The angular chart preserves the physical sector support and all bonds.
Every occupied pair slice is read in the original row frames. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration
open Channel.Filtration.ReplayOp
open scoped Classical
variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} (n : NormalModel pin b M L E y)

open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Pauli.Change
open Oracle.Chart.Weyl Oracle.Modular.UniformNormalMenus.NormalBook Oracle.Transfer
local notation "S" => n.scan.Selection

theorem phaseProductChange (t u : ∀ w,Local.Directions (n.scan.r.localDirections w)) (v : W)
    (a : n.scan.Selection.LabelsAt v) :
    ProductChange ((S).ketAt (n.scan.r.updated n.scan.adjusted t) v a)
      ((S).ketAt (n.scan.r.updated n.scan.adjusted u) v a) :=
  (shifted_change n.scan.diagonal a (n.scan.adjusted v) (t v) n.restart.valid).symmetric.trans
    (shifted_change n.scan.diagonal a (n.scan.adjusted v) (u v) n.restart.valid)

theorem phase_bond (t u : ∀ w,Local.Directions (n.scan.r.localDirections w)) (v : W)
    (a : n.scan.Selection.LabelsAt v) {c d : ℂ}
    (r : Ready (c • (S).ketAt (n.scan.r.updated n.scan.adjusted t) v a))
    (s : Ready (d • (S).ketAt (n.scan.r.updated n.scan.adjusted u) v a))
    (i j : (S).Positions v) : r.Bond i j ↔ s.Bond i j := by
  have hc : c ≠ 0 := fun eq => ready_live r (by rw [eq,zero_smul])
  have hd : d ≠ 0 := fun eq => ready_live s (by rw [eq,zero_smul])
  exact ((n.phaseProductChange t u v a).scaled hc hd).bond_iff r s i j

theorem gauged_word (t : ∀ w,Local.Directions (n.scan.r.localDirections w))
    (v : W) (a : n.scan.Selection.LabelsAt v) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z,
      n.placement.gaugedTable n.gauge t v (n.placement.viewed.word v a z) =
        c * ket n.placement.slots (n.scan.r.updated n.scan.adjusted t) v a z := by
  cases n.gauge with
  | none =>
    refine ⟨1,one_ne_zero,fun z => ?_⟩
    rw [one_mul]
    exact n.placement.viewed.word_all n.scan.adjusted t v a z
  | some β =>
    let z₀ : Config ((S).Row v a) := Classical.arbitrary _
    let c := angleUnit (Physical.angleExponent pin (n.placement.plan.sectorAngle β) v
      (n.placement.viewed.word v a z₀))
    refine ⟨c,Complex.exp_ne_zero _,fun z => ?_⟩
    rw [n.placement.gaugedTable_entry,n.placement.viewed.exponent_word β v a z z₀]
    exact congrArg (c * ·) (n.placement.viewed.word_all n.scan.adjusted t v a z)

theorem gauged_pair_projective (t : ∀ w,Local.Directions (n.scan.r.localDirections w))
    (v : W) (a : n.scan.Selection.LabelsAt v) (i j : (S).Positions v) (different : i ≠ j)
    {b : ℂ} (hb : b ≠ 0) (Q : Paired (b • (S).ketAt (n.scan.r.updated n.scan.adjusted t) v a) i j)
    (z : PairRest (D := (S).Row v a) i j)
    (live : readPairColumn i j different
      (fun x => n.placement.gaugedTable n.gauge t v (n.placement.viewed.word v a x)) z ≠ 0) :
    ∃ c : ℂ,c ≠ 0 ∧ readPairColumn i j different
      (fun x => n.placement.gaugedTable n.gauge t v (n.placement.viewed.word v a x)) z =
        c • ((rowFrame n.placement.slots v a i).val * Q.W * ((rowFrame n.placement.slots v a j).val)ᵀ) := by
  let f := n.scan.r.updated n.scan.adjusted t
  let U (p : (S).Positions v) := (rowFrame n.placement.slots v a p).val
  let g := fun x => n.placement.gaugedTable n.gauge t v (n.placement.viewed.word v a x)
  obtain ⟨κ,_,row⟩ := n.gauged_word t v a
  obtain ⟨base,pivot,cut⟩ := paired_coordinates different Q
  have shape : ∃ c : ℂ, g = c • (Pauli.Change.kron U *ᵥ (b • (S).ketAt f v a)) := by
    refine ⟨κ / b,?_⟩
    rw [Matrix.mulVec_smul,smul_smul,div_mul_cancel₀ _ hb]
    exact funext row
  exact selectedPairColumn_projective i j different U (b • (S).ketAt f v a)
    g Q.W base pivot cut shape z live

end Holant.Many.Restart.EmpiricalScan.NormalModel
