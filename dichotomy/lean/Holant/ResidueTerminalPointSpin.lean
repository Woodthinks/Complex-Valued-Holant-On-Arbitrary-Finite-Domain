import Holant.ClassicalRouteSlotSpinUnit
import Holant.ClassicalRouteChartFrame
import Holant.ResidueTerminalPortRawGauge
import Holant.MachineTerminalSectorUnitFamily

/-! The actual playback frame and the same-place native local unit
give a single spin frame at a physical point. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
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

local notation "S" => n.scan.Selection

/-- A local point unit acts reciprocally on its own sector mask and as
one on the rest of the physical alphabet. -/
def pointOuterUnit (_P : n.Playback) (q : (S).Point)
    (h : ((S).item q.1).L.T q.2.1 q.2.2 → n.place.Aˣ) : D → n.place.Aˣ :=
  slotUnitExtension (PartialGrid.slot (n.placement.viewed.loc q.1) q.2.1)
    q.2.2 (fun x => (h x)⁻¹)

theorem pointOuterUnit_at (q : (S).Point)
    (h : ((S).item q.1).L.T q.2.1 q.2.2 → n.place.Aˣ)
    (w : Word (((S).item q.1).L.T q.2.1)) :
    P.pointOuterUnit q h (n.placement.viewed.loc q.1 ⟨q.2.1,w⟩) = (h (w q.2.2))⁻¹ := by
  exact slotUnitExtension_at (PartialGrid.slot (n.placement.viewed.loc q.1) q.2.1)
    q.2.2 (fun x => (h x)⁻¹) w

/-- The chosen units may be fixed once per point, independently of the
physical row in which that point is visited. -/
def pointSpinFrame (g : Physical.Group k C D) (q : (S).Point)
    (h : ((S).item q.1).L.T q.2.1 q.2.2 → n.place.Aˣ) : Pauli.Route.SpinFrame D k :=
  (P.frame g q.1).routeSpin.withDiagonalUnits
    (fun x => Units.map n.place.reduce (P.pointOuterUnit q h x))

/-- All sector units of one formal physical slot are assembled into a
single ambient unit, so every visit uses the same frame. -/
def formalOuterUnit (_P : n.Playback) (q : (S).Formal)
    (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ) : D → n.place.Aˣ :=
  sectorUnitFamily (fun j => PartialGrid.slot (n.placement.viewed.loc q.1) j)
    (fun _ => q.2) (fun j a => (h j a)⁻¹)

theorem formalOuterUnit_at (q : (S).Formal)
    (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ)
    (j : (S).J q.1) (w : Word (((S).item q.1).L.T j)) :
    P.formalOuterUnit q h (n.placement.viewed.loc q.1 ⟨j,w⟩) = (h j (w q.2))⁻¹ := by
  apply sectorUnitFamily_at
  intro a b different x y
  exact sigma_sector_disjoint (n.placement.viewed.loc q.1) a b different x y

/-- On a particular sector the formal unit acts exactly like that
sector's point unit, under any interpretation of the place ring. -/
theorem formalOuterUnit_inclusion {F : Type} [Field F] (φ : n.place.A →+* F)
    (q : (S).Formal)
    (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ) (j : (S).J q.1) :
    let point : (S).Point := ⟨q.1,j,q.2⟩
    let e := PartialGrid.slot (n.placement.viewed.loc q.1) j
    Matrix.diagonal (fun x => φ (P.formalOuterUnit q h x).val) * inc F e =
      Matrix.diagonal (fun x => φ (P.pointOuterUnit point (h j) x).val) * inc F e := by
  ext x w
  rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
  by_cases same : x = n.placement.viewed.loc q.1 ⟨j,w⟩
  · subst x
    rw [P.formalOuterUnit_at q h j w,P.pointOuterUnit_at ⟨q.1,j,q.2⟩ (h j) w]
  · have zero : inc F (PartialGrid.slot (n.placement.viewed.loc q.1) j) x w = 0 := by
      change (if x = n.placement.viewed.loc q.1 ⟨j,w⟩ then (1 : F) else 0) = 0
      exact ite_eq_right same
    rw [zero,mul_zero,mul_zero]

/-- The physical route comparison is indexed by a formal slot, rather
than by a sector or by an input visit. -/
def formalSpinFrame (g : Physical.Group k C D) (q : (S).Formal)
    (h : ∀ j : (S).J q.1,((S).item q.1).L.T j q.2 → n.place.Aˣ) : Pauli.Route.SpinFrame D k :=
  (P.frame g q.1).routeSpin.withDiagonalUnits
    (fun x => Units.map n.place.reduce (P.formalOuterUnit q h x))

end Holant.Many.Restart.EmpiricalScan.NormalModel.Playback
