import Holant.ResiduePhaseColumnRead
import Holant.MachineRouteGaugePullbackCompose

/-! Incorporate the two extra unit factors into the endpoint gauges.
The numerical key, including its inverse, stays fixed. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.JointFrame
open scoped Classical

variable {X A L : Type} [Fintype X] [Fintype A] [Field L]
  {P : Matrix X X L}

private theorem same_maps {x y : SlotLift P A} (hu : x.U = y.U) (hv : x.V = y.V) :
    x = y := by
  cases x
  cases y
  congr

variable [DecidableEq A]

theorem pullBy_twice (s : SlotLift P A) {F F' E E' : Matrix A A L}
    (fi : F * F' = 1 ∧ F' * F = 1) (ei : E * E' = 1 ∧ E' * E = 1)
    (hi : (F * E) * (E' * F') = 1 ∧ (E' * F') * (F * E) = 1) :
    (s.pullBy F F' fi.1 fi.2).pullBy E E' ei.1 ei.2 =
      s.pullBy (F * E) (E' * F') hi.1 hi.2 := by
  apply same_maps
  · change s.U * stack F F' * stack E E' = s.U * stack (F * E) (E' * F')
    rw [Matrix.mul_assoc,stack_mul]
  · change stack E' E * (stack F' F * s.V) = stack (E' * F') (F * E) * s.V
    rw [← Matrix.mul_assoc,stack_mul]

end Holant.Oracle.Transfer.SlotLift

namespace Holant.Pauli.Route.Comparison
open Matrix Oracle.Chart.Transfer Oracle.Transfer
open scoped Classical

variable {D A K L : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Field K] [Field L] {r d : ℕ} (e : Fin d ≃ D × D)
  (ν : Descent.Place L) (φ : K →+* L) (a b : SpinFrame D L)
  {P Q : Matrix (Fin d) (Fin d) ℂ} {P₀ Q₀ : Matrix (Fin d) (Fin d) K}
  (s : SlotLift P A) (u : SlotLift Q A) (sr : SlotLift P₀ A) (tr : SlotLift Q₀ A)
  {F F' G G' : Matrix A A L} (fi : F * F' = 1 ∧ F' * F = 1) (gi : G * G' = 1 ∧ G' * G = 1)
  {M : Matrix A A ℂ} {B B' : Matrix A A L} {R R' : Matrix A A K}

local notation "g₀" => numberedGauge e (Prod.snd a)
local notation "h₀" => numberedGauge e (Prod.snd b)

variable {U U' V V' Z : Matrix A A L}
  (ui : U * U' = 1 ∧ U' * U = 1) (vi : V' * V = 1 ∧ V * V' = 1)

local notation "source₀" => Along.SlotCoordinates.reframe
  (((sr.mapField φ).pullBy F F' fi.1 fi.2).pullBy U U' ui.1 ui.2) g₀
local notation "target₀" => Along.SlotCoordinates.reframe
  (((tr.mapField φ).pullBy G G' gi.1 gi.2).pullBy V' V vi.1 vi.2) h₀

theorem read_weighted_column
    (along : Along ν M B) (base : B * B' = 1 ∧ B' * B = 1)
    (numeric : R.map φ * R'.map φ = 1 ∧ R'.map φ * R.map φ = 1 ∧
       ∃ c : L,c ≠ 0 ∧ R.map φ = c • (F * Z * G'))
    (w : L) (hw : w ≠ 0) (weighted : Z = w • (U * B * V))
    (sourceU : Along ν s.U (source₀).U) (sourceV : Along ν s.V (source₀).V)
    (targetU : Along ν u.U (target₀).U) (targetV : Along ν u.V (target₀).V)
    (physicalForward physicalBackward : Matrix (Fin d) (Fin d) ℂ)
    (pf : (numberedGauge e a.1).U * physicalForward * (numberedGauge e b.1).V =
      s.bridge u M M⁻¹)
    (pb : (numberedGauge e b.1).U * physicalBackward * (numberedGauge e a.1).V =
      u.bridge s M⁻¹ M)
    {key : Key r d K} {left right : Fin r}
    (formula : key = (left,right,ClassicalSum.Cycle.Transition.C
      (sr.bridge tr R R') (tr.bridge sr R' R))) :
    (Comparison.ofSpinFrames e ν.A.subtype ν.reduce φ Subtype.val_injective).reads a b
      (ClassicalSum.Cycle.Transition.C physicalForward physicalBackward) key.2.2 := by
  have li : (F * U) * (U' * F') = 1 ∧ (U' * F') * (F * U) = 1 :=
    ⟨gauge_inverse_compose _ _ _ _ ui.1 fi.1, gauge_inverse_compose _ _ _ _ fi.2 ui.2⟩
  have ri : (G * V') * (V * G') = 1 ∧ (V * G') * (G * V') = 1 :=
    ⟨gauge_inverse_compose _ _ _ _ vi.1 gi.1, gauge_inverse_compose _ _ _ _ gi.2 vi.2⟩
  rw [(sr.mapField φ).pullBy_twice fi ui li] at sourceU sourceV
  rw [(tr.mapField φ).pullBy_twice gi vi ri] at targetU targetV
  obtain ⟨leftInv,rightInv,c,hc,projective⟩ := numeric
  exact read_column e ν φ a b s u sr tr (R := R) (R' := R') li ri along base
    ⟨leftInv,rightInv,c * w,mul_ne_zero hc hw,
      projective_pair_compose _ _ _ _ _ _ _ c w projective weighted⟩
    sourceU sourceV targetU targetV physicalForward physicalBackward pf pb formula

end Holant.Pauli.Route.Comparison
