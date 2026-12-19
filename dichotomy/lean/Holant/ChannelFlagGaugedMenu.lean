import Holant.ChannelFlagPrimeConditions
import Holant.ChannelFlagGaugedRead
import Holant.ChannelFlagSurveyScale
import Holant.ScalarSectorGauge

/-! The phase normalization on whole classical blocks is compatible
with the same integral descent reports and fine survey. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Pauli Cook.Directed Channel.Filtration Descent
open Channel.Filtration.Physical (Input Surveys Respects angleGauge)
open Channel.Filtration.ReplayOp
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M) {L : Finset ℂ}

abbrev BlockAngles := ∀ c,s.Selection.J (headAt pin c) → ℝ

def frames (a : Option (BlockAngles (s := s))) : Many.Group C D :=
  match a with
  | none => P.plan.u
  | some a => angleGauge (P.plan.sectorAngle a) * P.plan.u

theorem frames_respects (a : Option (BlockAngles (s := s))) :
    Respects (s.r.refined pin) (P.frames a) := by
  cases a with
  | none => exact P.plan.preserves
  | some a => exact (Physical.angleGauge_respects _ _).mul _ P.plan.preserves

theorem frames_unitary (a : Option (BlockAngles (s := s))) :
    ∀ c,Triangular.dot (P.frames a c) = 1 := by
  cases a with
  | none => exact P.plan.unitary
  | some a => exact Physical.angleGauge_mul_unitary _ _ P.plan.unitary

abbrev gaugedTable (a : Option (BlockAngles (s := s)))
    (t : ∀ u, Local.Directions (s.r.localDirections u)) :=
  Many.Local.act pin (P.frames a) (d.sites.pad (s.r.coordinatesAt s.adjusted t))

def fittedWithGauge (a : Option (BlockAngles (s := s)))
    (t : ∀ u, Local.Directions (s.r.localDirections u))
    (c : W → ℂ) (hc : ∀ w,c w ≠ 0) (hprod : ∏ w,c w = d.form.scale)
    (hphase : ∀ w, Local.UnitPalette v L (s.r.labelsAt pin w) (P.gaugedTable a t w)) :
    Fitted d b L where
  r := s.r
  w := s.adjusted
  t := t
  c := c
  nonzero := hc
  scales := hprod
  arity := s.arity
  u := P.frames a
  preserves := P.frames_respects a
  unitary := P.frames_unitary a
  phases := hphase

theorem gaugedTable_entry (a : BlockAngles (s := s))
    (t : ∀ u, Local.Directions (s.r.localDirections u)) (w : W) (x : I w → D) :
    P.gaugedTable (some a) t w x =
      Channel.angleUnit (Physical.angleExponent pin (P.plan.sectorAngle a) w x) * P.table t w x := by
  change Many.Local.act pin (angleGauge (P.plan.sectorAngle a) * P.plan.u) _ w x = _
  rw [Physical.act_mul,Physical.angleGauge_act]

theorem integral_menu_gauged (a : BlockAngles (s := s))
    (t : ∀ u, Local.Directions (s.r.localDirections u))
    (c : W → ℂ) (hc : ∀ w,c w ≠ 0) (hprod : ∏ w,c w = d.form.scale)
    (hphase : ∀ w, Local.UnitPalette v L (s.r.labelsAt pin w) (P.gaugedTable (some a) t w))
    {p n : ℕ} [CharP k p] (hp : p.Prime) (hv : v.Rational p)
    (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n) (hn : 0 < n)
    {extra : Set ℂ} (hprime : MenuPrimeConditions D b L extra hn v p)
    {normal : Input k D I → Prop}
    (hout : normal ((P.fittedWithGauge (some a) t c hc hprod hphase).entry hp hv hprime.admissible).answer) :
    Nonempty (Menu p normal d) := by
  let m := P.fittedWithGauge (some a) t c hc hprod hphase
  let entry := m.entry hp hv hprime.admissible
  let core := P.source t
  let grid := P.plan.grids core.physical
  let Q := core.surveys
  let τ (w : W) (j : (Q w).T) := Channel.angleUnit
    (Physical.angleExponent pin (P.plan.sectorAngle a) w (P.viewed.word w j.val.1 j.val.2))
  have hτ (w : W) (j : (Q w).T) : τ w j ≠ 0 := Complex.exp_ne_zero _
  have hrow (w : W) (j : (Q w).T) (x : ((Q w).fine j).Word) :
      m.table w (((Q w).fine j).row x) = τ w j * P.table t w (((Q w).fine j).row x) := by
    rw [show m.table w (((Q w).fine j).row x) = P.gaugedTable (some a) t w (((Q w).fine j).row x) from rfl,
      P.gaugedTable_entry]
    apply congrArg (· * P.table t w (((Q w).fine j).row x))
    apply congrArg Channel.angleUnit
    let J : Plan.Viewed.Branch P.slots (s.r.updated s.adjusted t) w := j
    let x₀ : (P.viewed.chart core.physical w J.val.1 J.val.2).Word := x
    change Physical.angleExponent pin (P.plan.sectorAngle a) w
      ((P.viewed.chart core.physical w J.val.1 J.val.2).row x₀) =
      Physical.angleExponent pin (P.plan.sectorAngle a) w (P.viewed.word w J.val.1 J.val.2)
    exact (congrArg (Physical.angleExponent pin (P.plan.sectorAngle a) w)
      (P.viewed.embedded core.physical w J.val.1 J.val.2 x₀)).trans
      (P.viewed.exponent_word a w J.val.1 _ J.val.2)
  have hdual (w : W) (j : (Q w).T) (x : ((Q w).fine j).Word) :
      m.opposite w (((Q w).fine j).row x) = star (τ w j) * star (P.table t w (((Q w).fine j).row x)) := by
    change star (m.table w (((Q w).fine j).row x)) = _
    rw [hrow,star_mul,mul_comm]
  have hsupport (w : W) (x : I w → D) (hx : m.table w x ≠ 0) : P.table t w x ≠ 0 := by
    change P.gaugedTable (some a) t w x ≠ 0 at hx
    rw [P.gaugedTable_entry] at hx
    exact right_ne_zero_of_mul hx
  let Q' : Surveys pin (fun c => (grid c).data) m.table m.opposite :=
    Q.scale τ (fun w j => star (τ w j)) hτ (fun w j => star_ne_zero.mpr (hτ w j)) hrow hdual hsupport
  have hqc : Surveys.Cohesive Q' := Q.scale_cohesive core.surveys_cohesive
    τ (fun w j => star (τ w j)) hτ (fun w j => star_ne_zero.mpr (hτ w j)) hrow hdual hsupport
  have hqb := core.budget d.aligned P.opposite (s.phased_recurrent t) hperiod hn
  have hb : Link.Form.Budget (Physical.combined pin (fun c => (grid c).data) Q')
      (Compressed.bound (Fintype.card D) hn) := Q.scale_budget hqb
    τ (fun w j => star (τ w j)) hτ (fun w j => star_ne_zero.mpr (hτ w j)) hrow hdual hsupport
  obtain ⟨g⟩ := Surveys.available (v := v) (f := entry.h) (d := entry.dual)
      Q' hprime.large m.arity entry.opposite entry.palette hqc
  let o := s.observed m rfl rfl
  have hr := entry.reports_saturated_gauged grid o.w m.t o.replayed hprime.spectral
    (m.r.quarterFactor o.z _) (m.r.quarterFactor_good o.z v
      (fun x hx => hprime.spectral x (.inl (.inl hx)))) (by
        change Physical.Multiple pin (m.r.refined pin) (m.r.quarterFactor o.z _) m.table
          (Local.act pin m.u (d.sites.pad (m.r.coordinatesAt o.w m.t)))
        rw [Fitted.table,o.fit]
        exact (m.r.quarter_chart o.z o.w m.t d.aligned o.finite).act m.preserves) (by
      intro c j
      exact ⟨Channel.angleUnit (a c j),Channel.angleUnit_star _,P.plan.sectorAngle_columns a c j⟩)
  exact ⟨entry.menu hp hprime.large (fun c => (grid c).data)
    (Surveys.take (v := v) (f := entry.h) (d := entry.dual) Q' g)
    (fun c => (grid c).refined) (fun c => (grid c).marked) hr hprime.bound
    (Surveys.budget (v := v) (f := entry.h) (d := entry.dual) Q' g hb) hout⟩

end Holant.Many.Restart.EmpiricalScan.Placed
