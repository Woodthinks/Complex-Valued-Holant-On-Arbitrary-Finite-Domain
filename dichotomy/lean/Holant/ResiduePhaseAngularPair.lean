import Holant.ResiduePhaseRow
import Holant.ResidueTerminalTracePairAlong
import Holant.MachineRoutePairProjectiveReindex

/-! An angular table at one fixed row admits a complex pair lift
in the very same letters used to read the finite-field column. -/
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

open Oracle.Chart.Transfer

set_option maxHeartbeats 1600000 in
theorem aligned_angular_pair (v : W) (row : n.scan.Selection.LabelsAt v)
    (i j : n.scan.Selection.Positions v) (diff : i ≠ j)
    {I₀ I₁ : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] [Fintype I₁] [DecidableEq I₁]
    (leftLetter : I₀ ≃ (S).Row v row i)
    (rightLetter : I₁ ≃ (S).Row v row j) (align : I₀ ≃ I₁)
    (slice : PairRest (D := (S).Row v row) i j)
    (P : Matrix I₀ I₁ k) (Q : Matrix I₀ I₀ k)
    (origin : P = (readPairColumn i j diff (fun w =>
      Descent.reduce n.place n.actualPrimal v (n.placement.viewed.word v row w)) slice).submatrix
        leftLetter rightLetter)
    (inv : P.submatrix id align * Q = 1 ∧ Q * P.submatrix id align = 1)
    {u : ∀ w,Channel.Filtration.Local.Directions (n.scan.r.localDirections w)}
    (hu : n.Angular u)
    {scale : ℂ} (scaleLive : scale ≠ 0)
    (paired : Paired (scale • (S).ketAt (n.scan.r.updated
      n.scan.adjusted (n.phase + u)) v row)
        i j) :
    let first := leftLetter
    let second := rightLetter
    let U := ((rowFrame n.placement.slots v row i).val).submatrix first first
    let V := (((rowFrame n.placement.slots v row j).val).submatrix second second)ᵀ
    let M := (paired.W.submatrix first second).submatrix id align
    ∃ c : ℂ,c ≠ 0 ∧ Along n.place
      (c • (U * M * (V.submatrix align align))) (P.submatrix id align) := by
  dsimp only
  let first := leftLetter
  let second := rightLetter
  let word := n.placement.viewed.word v row
  let g := fun a => n.placement.gaugedTable n.gauge (n.phase+u) v (word a)
  let C := readPairColumn i j diff g slice
  have lift : Along n.place ((C.submatrix first second).submatrix id align) (P.submatrix id align) := by
    have entry (a : Pauli.Change.Config ((S).Row v row)) :
        n.place.ReadsScalar (g a) (n.place.reduce (n.actualPrimal v (word a))) :=
      hu.table v (word a)
    choose G eq read using entry
    have e : n.place.A.subtype ∘ G = g := funext eq
    have r : n.place.reduce ∘ G = fun a => Descent.reduce n.place n.actualPrimal v (word a) :=
      funext read
    have h := Along.native_pair_slice n.place i j
      diff G slice
    rw [e,r] at h
    rw [origin]
    exact (h.submatrix first second).submatrix id align
  have live : C ≠ 0 := by
    have h := Along.source_nonzero_of_residue n.place lift (by
      intro bad
      have e := inv.1
      rw [bad,Matrix.zero_mul] at e
      exact zero_ne_one e)
    exact fun bad => h (by rw [bad]; rfl)
  obtain ⟨c,hc,eq⟩ := n.gauged_pair_projective (n.phase+u) v row
    i j diff scaleLive paired slice live
  let U := (rowFrame n.placement.slots v row i).val
  let V := (rowFrame n.placement.slots v row j).val
  have reindexed := Oracle.Transfer.projective_pair_reindex first second _ paired.W U V c eq
  have aligned := Oracle.Transfer.weighted_pair_align _ _ (U.submatrix first first)
    ((V.submatrix second second)ᵀ) align c reindexed
  change (C.submatrix first second).submatrix id align = _ at aligned
  rw [aligned] at lift
  exact ⟨c,hc,lift⟩

end Holant.Many.Restart.EmpiricalScan.NormalModel
