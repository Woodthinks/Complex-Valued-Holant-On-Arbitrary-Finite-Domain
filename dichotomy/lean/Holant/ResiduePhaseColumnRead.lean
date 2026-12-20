import Holant.ResidueTerminalTracePairAlong
import Holant.ClassicalRoutePureGaugeComparison

/-! A pair of slots in a common basis. The witness for the physical
column may be any integral lift of the prescribed numerical column. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
noncomputable section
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
local notation "source₀" => Along.SlotCoordinates.reframe ((sr.mapField φ).pullBy F F' fi.1 fi.2) g₀
local notation "target₀" => Along.SlotCoordinates.reframe ((tr.mapField φ).pullBy G G' gi.1 gi.2) h₀

set_option maxHeartbeats 1350000 in
theorem read_column
    (along : Along ν M B) (base : B * B' = 1 ∧ B' * B = 1)
    (numeric : R.map φ * R'.map φ = 1 ∧ R'.map φ * R.map φ = 1 ∧
       ∃ c : L,c ≠ 0 ∧ R.map φ = c • (F * B * G'))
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
  let g := numberedGauge e a.2
  let h := numberedGauge e b.2
  let us := g.U * sr.U.map φ
  let vs := sr.V.map φ * g.V
  let ut := h.U * tr.U.map φ
  let vt := tr.V.map φ * h.V
  obtain ⟨rback,_,c,hc,projective⟩ := numeric
  obtain ⟨_,_,backAlong⟩ := Along.integral_slice_inverse ν along base.1 base.2
  obtain ⟨su,sv,tu,tv⟩ := Along.framed_pair (sr.mapField φ) (tr.mapField φ) F F' G G' fi gi g h
  have nf : g.U * (sr.bridge tr R R').map φ * h.V = us * between (R.map φ) (R'.map φ) * vt := by
    rw [Oracle.Transfer.map_slot_bridge]
    simp only [us,vt,Matrix.mul_assoc]
  have nb : h.U * (tr.bridge sr R' R).map φ * g.V = ut * between (R'.map φ) (R.map φ) * vs := by
    rw [Oracle.Transfer.map_slot_bridge]
    simp only [ut,vs,Matrix.mul_assoc]
  rw [formula]
  exact pure_visit_projective_slots e a b s u (source₀) (target₀)
    sourceU sourceV targetU targetV along backAlong F F' G G' fi.2 gi.2 gi.1 base.2
    us ut vs vt (R.map φ) (R'.map φ) c hc su sv tu tv projective rback
    physicalForward physicalBackward (sr.bridge tr R R') (tr.bridge sr R' R) pf pb nf nb

end Holant.Pauli.Route.Comparison
