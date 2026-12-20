import Holant.ResidueTerminalPortRawGauge
import Holant.ResidueTerminalRawNativeAlong

/-! The actual physical raw slot with its native row gauge has the
same place representatives as the corresponding numerical mask slot. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
  Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl
open Channel.Filtration.ReplayOp Channel.Filtration.Controlled
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} {n : NormalModel pin b M L E y}
  (P : n.Playback)

private theorem diagonal_reindex {A R : Type} [Zero R] (d₁ d₂ : DecidableEq A)
    (v : A → R) : @Matrix.diagonal A R d₁ _ v = @Matrix.diagonal A R d₂ _ v := by
  have e : d₁ = d₂ := Subsingleton.elim _ _
  cases e
  rfl

set_option maxHeartbeats 660000 in
theorem actual_port_native_slot_along (q : Σ w,I w) (j : n.scan.Selection.J q)
    (i : (n.scan.Selection.item q).L.I)
    (unit : (Fintype.card (Rest ((n.scan.Selection.item q).L.T j) i) : k) ≠ 0)
    (h : (n.scan.Selection.item q).L.T j i → n.place.Aˣ) :
    let grid := (n.scan.Selection.item q).L
    let incK := inc k (PartialGrid.slot (n.placement.viewed.loc q) j)
    let X := (n.placement.slots q j i).val
    let H := Matrix.diagonal (fun x => n.place.A.subtype (h x).val)
    let H' := Matrix.diagonal (fun x => n.place.A.subtype ((h x)⁻¹).val)
    let Q := Matrix.diagonal (fun x => n.place.reduce (h x).val)
    let Q' := Matrix.diagonal (fun x => n.place.reduce ((h x)⁻¹).val)
    let source := stack (P.src q).g.val ((P.src q).g.val)ᴴ
    let target := stack ((P.src q).g.val)ᴴ (P.src q).g.val
    let raw := Slot.Hilbert.raw (grid.position i j)
    let back := (Fintype.card (Slot.rest (grid.T j) i) : ℂ)⁻¹ • rawᴴ
    Along n.place ((source * raw) * stack (Xᴴ * H') (H * X))
      ((stack incK incKᵀ * slotEmbedding (A := grid.T j) i) * stack Q' Q) ∧
    Along n.place (stack (H * X) (Xᴴ * H') * (back * target))
      (stack Q Q' * (slotReadback (A := grid.T j) i * stack incKᵀ incK)) := by
  let grid := (n.scan.Selection.item q).L
  let X := (n.placement.slots q j i).val
  have isometry : X * Xᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (n.placement.slots q j i).property
  have along := Along.raw_native_mask_along n.place
    (PartialGrid.slot (n.placement.viewed.loc q) j) i unit h X Xᴴ (by
      refine isometry.trans ?_
      exact congrArg (fun e : DecidableEq ((n.scan.Selection.item q).L.T j i) =>
        @OfNat.ofNat (Matrix ((n.scan.Selection.item q).L.T j i) ((n.scan.Selection.item q).L.T j i) ℂ)
          1 (@One.toOfNat1 _ (@Matrix.one _ ℂ e _ _))) (Subsingleton.elim _ _))
  dsimp only [Slot.Grid.position]
  rw [P.actual_port_raw_slot q j i,P.actual_port_raw_slot_back q j i]
  simp only [inc_adjoint]
  dsimp only at along
  simp only [@diagonal_reindex _ ℂ _ (fun a b => Classical.propDecidable (a = b)) (grid.eq j i),
    @diagonal_reindex _ k _ (fun a b => Classical.propDecidable (a = b)) (grid.eq j i)] at along
  exact along

/-- In book coordinates the only physical letter gauge is the unitary
rowFrame; its two rectangular matrices specialize to the mask slot. -/
theorem actual_port_book_slot_along (q : Σ w,I w) (j : n.scan.Selection.J q)
    (i : (n.scan.Selection.item q).L.I)
    (unit : (Fintype.card (Rest ((n.scan.Selection.item q).L.T j) i) : k) ≠ 0) :
    let grid := (n.scan.Selection.item q).L
    let E := inc k (PartialGrid.slot (n.placement.viewed.loc q) j)
    let X := (n.placement.slots q j i).val
    let source := stack (P.src q).g.val ((P.src q).g.val)ᴴ
    let target := stack ((P.src q).g.val)ᴴ (P.src q).g.val
    let raw := Slot.Hilbert.raw (grid.position i j)
    let back := (Fintype.card (Slot.rest (grid.T j) i) : ℂ)⁻¹ • rawᴴ
    Along n.place ((source * raw) * stack Xᴴ X)
      (stack E Eᵀ * slotEmbedding (A := grid.T j) i) ∧
    Along n.place (stack X Xᴴ * (back * target))
      (slotReadback (A := grid.T j) i * stack Eᵀ E) := by
  have h := P.actual_port_native_slot_along q j i unit (fun _ => 1)
  simpa [Matrix.diagonal_one,Oracle.Chart.JointFrame.stack_one,
    Matrix.one_mul,Matrix.mul_one] using h

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
