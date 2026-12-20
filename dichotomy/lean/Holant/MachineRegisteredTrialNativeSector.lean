import Holant.ClassicalRegisteredFrameUnit
import Holant.MachineRegisteredTrialNative
import Holant.ResidueTerminalFormalUnitInverse

/-! The replayed incidence projector in the diagonal native spin
coordinates is the same mask projector as in the raw slot frame. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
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


open ClassicalSum.Cycle

set_option quotPrecheck false

local notation "W₀" => n.scan.Selection


theorem actual_port_native_sector (g : Physical.Group k C D)
    {p : ℕ} [CharP k p] (large : Fintype.card D < p)
    (q₀ : (W₀).Formal) (j₀ : (W₀).J q₀.1)
    (h : ∀ j : (W₀).J q₀.1,((W₀).item q₀.1).L.T j q₀.2 → n.place.Aˣ)
    {J : Type} [Field J] {ι : J →+* k} {R : Matrix (D × D) (D × D) J}
    (read : (P.frame g q₀.1).HoldsMatrixSector n.place ι
      ((W₀).pointSpace (pointAt q₀ j₀)) R)
    {r : ℕ} (idx : Fin r ≃ D × D) :
    let frame := P.formalSpinFrame g q₀ h
    let c := Pauli.Route.numberedGauge idx frame.1
    let b := Pauli.Route.numberedGauge idx frame.2
    Along n.place (c.U * ((W₀).pointSpace (pointAt q₀ j₀)).submatrix idx idx * c.V)
      (b.U * (R.submatrix idx idx).map ι * b.V) := by
  let x := pointAt q₀ j₀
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
  let t := mask.routeSlot i unit
  have slots : Along n.place s.U t.U ∧ Along n.place s.V t.V := by
    change Along n.place (((P.frame g q).complexSpin.matrixLift.U * ((W₀).rawPointSlot x).U) *
      between Xᴴ X) t.U ∧ Along n.place (between X Xᴴ * (((W₀).rawPointSlot x).V *
      (P.frame g q).complexSpin.matrixLift.V)) t.V
    rw [(W₀).rawPointSlot_U x,(W₀).rawPointSlot_V x]
    exact P.actual_port_book_slot_along q j i unit
  have along := slots.1.mul slots.2
  rw [s.project] at along
  let u := fun a => Units.map n.place.reduce.toMonoidHom (P.formalOuterUnit q₀ h a)
  exact read.native_numbered_along along u (P.formalOuterUnit_preserves_slot n.place.reduce q₀ h j₀) idx

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
