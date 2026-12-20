import Holant.ClassicalRegisteredNativeRow
import Holant.ResidueTerminalPortNativeAlong
import Holant.ClassicalRouteChartFrame
import Holant.ResidueTerminalMaskSlotAlong

/-! Actual rows in playback coordinates give terminal models by
specializing their full transfer. The row-frame of the selected slot
is used once on each side of that transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Oracle.Chart.JointFrame
open scoped Classical

theorem spin_unit_of_embedding {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D]
    [Field K] {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
    {p : ℕ} [CharP K p] (e : JointFrame.Word A ↪ D) (i : I) (large : Fintype.card D < p) :
    (Fintype.card (A i) : K) ≠ 0 := by
  let w : Rest A i := Classical.arbitrary _
  let send (a : A i) := e ((Equiv.piSplitAt i A).symm (a,w))
  have inject : Function.Injective send := by
    intro a b same
    exact congrArg Prod.fst ((Equiv.piSplitAt i A).symm.injective (e.injective same))
  intro zero
  have low := Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff K p _).mp zero)
  exact large.not_ge (low.trans (Fintype.card_le_of_injective send inject))

end Holant.Oracle.Chart.Transfer.Along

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


open ClassicalSum.Cycle

private theorem one_eq_basis {B : Type} (d₁ d₂ : DecidableEq B) :
    (letI := d₁; (1 : Matrix B B ℂ)) = (letI := d₂; (1 : Matrix B B ℂ)) := by
  cases Subsingleton.elim d₁ d₂
  rfl
set_option quotPrecheck false

local notation "W₀" => n.scan.Selection

theorem actual_port_closed_native (g : Physical.Group k C D)
    {p : ℕ} [CharP k p] (large : Fintype.card D < p)
    {f : ∀ w,Pauli.Change.Config (Pauli.Local I (fun _ => D) w) → ℂ}
    (hf : (W₀).Flat f) (x : (W₀).Point)
    {T : MapOn (D × D) ℂ} {R : MapOn (D × D) k}
    (row : (W₀).ActualRow f x x T)
    (read : Along n.place ((P.frame g x.1).complexSpin.matrixLift.reframe
      (P.frame g x.1).complexSpin.matrixLift T) R) :
    Nonempty (ClosedNativeReturn R) := by
  let q := x.1
  let j := x.2.1
  let i := x.2.2
  let grid := ((W₀).item q).L
  let e := PartialGrid.slot (n.placement.viewed.loc q) j
  let X := (n.placement.slots q j i).val
  have right : X * Xᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (n.placement.slots q j i).property
  have left : Xᴴ * X = 1 := mul_eq_one_comm.mp right
  let s := returnSlot x (P.frame g x.1).complexSpin X Xᴴ left right
  let mask := Fits.mask (A := grid.T j) k e
  have unit := Along.rest_unit_of_embedding (K := k) (A := grid.T j) e i large
  have dim := Along.spin_unit_of_embedding (K := k) (A := grid.T j) e i large
  let t := mask.routeSlot i unit
  have slots : Along n.place s.U t.U ∧ Along n.place s.V t.V := by
    change Along n.place (((P.frame g q).complexSpin.matrixLift.U * ((W₀).rawPointSlot x).U) *
      between Xᴴ X) t.U ∧ Along n.place (between X Xᴴ * (((W₀).rawPointSlot x).V *
      (P.frame g q).complexSpin.matrixLift.V)) t.V
    rw [(W₀).rawPointSlot_U x,(W₀).rawPointSlot_V x]
    exact P.actual_port_book_slot_along q j i unit
  rcases row.native_form (P.frame g x.1).complexSpin X Xᴴ left right hf with
    ⟨M,N,mn,nm,form⟩ | reset
  · rw [form] at read
    exact mask.pure_specialization i unit dim slots.1 slots.2 M N
      (mn.trans (one_eq_basis _ _)) (nm.trans (one_eq_basis _ _)) read
  · rw [reset] at read
    exact mask.reset_specialization i unit dim slots.1 slots.2 read

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
