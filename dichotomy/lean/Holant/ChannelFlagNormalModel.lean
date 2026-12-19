import Holant.ChannelFlagGaugedMenu
import Holant.ResidueIncidenceUnits

/-! Keep the witnessed scan and its integral coordinate data in the
normal form produced by descent. The input evaluator uses this record
for correctness of computations made from the unmarked input. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan
open Channel.Filtration Descent Pauli Cook.Directed
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]

structure NormalModel (pin : (Σ u,I u) ≃ C × Bool) (b : ℕ)
    (M : FiniteForm.Menu) (L : Finset ℂ) (extra : Set ℂ) (y : Input k D I) where
  p : ℕ
  [characteristic : CharP k p]
  prime : p.Prime
  place : Place k
  rational : place.Rational p
  input : Input place.A D I
  restart : Data place pin input
  scan : EmpiricalScan restart b
  placement : Placed scan M
  gauge : Option (Placed.BlockAngles (s := scan))
  phase : ∀ u, Local.Directions (scan.r.localDirections u)
  scalar : W → ℂ
  nonzero : ∀ w, scalar w ≠ 0
  product : ∏ w, scalar w = restart.form.scale
  palette : ∀ w, Local.UnitPalette place L (scan.r.labelsAt pin w) (placement.gaugedTable gauge phase w)
  period : ℕ
  positive : 0 < period
  periodic : scan.Selection.Period (scan.r.updated scan.adjusted phase) period
  conditions : MenuPrimeConditions D b L extra positive place p
  output : y = ((placement.fittedWithGauge gauge phase scalar nonzero product palette).entry
    prime rational conditions.admissible).answer

namespace NormalModel
variable {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (s : NormalModel pin b M L extra y)

abbrev fitted := s.placement.fittedWithGauge s.gauge s.phase s.scalar s.nonzero s.product s.palette

def entry : ChartEntry s.restart s.p b L := by
  let _ : CharP k s.p := s.characteristic
  exact s.fitted.entry s.prime s.rational s.conditions.admissible

theorem local_factors :
    ∃ (a : W → k) (H : ∀ w, I w → D → k), (∀ w, a w ≠ 0) ∧ (∀ w i x, H w i x ≠ 0) ∧
      ∀ w x, y w x =
        (a w * ∏ i, H w i (s.scan.r.refined pin (Physical.edge pin w i) (x i))) *
          reduce s.place s.entry.h w x := by
  let _ : CharP k s.p := s.characteristic
  obtain ⟨a,H,ha,hH,he⟩ := s.fitted.entry_answer_factored s.prime s.rational s.conditions.admissible
  exact ⟨a,H,ha,hH,fun w x => (congrArg (fun t : Input k D I => t w x) s.output).trans (he w x)⟩

end NormalModel

namespace Placed
variable {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {v : Place k} {X : Input v.A D I} {d : Data v pin X} {s : EmpiricalScan d b}
  (P : Placed s M) (t : ∀ u, Local.Directions (s.r.localDirections u))
  {p n : ℕ} [CharP k p] (hp : p.Prime) (hv : v.Rational p)

include hp hv in
theorem integral_menu_with_model (c : W → ℂ) (hc : ∀ w, c w ≠ 0) (hprod : ∏ w, c w = d.form.scale)
    (hphase : ∀ w, Local.UnitPalette v L (s.r.labelsAt pin w) (P.table t w))
    (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n) (hn : 0 < n)
    {extra : Set ℂ} (hprime : MenuPrimeConditions D b L extra hn v p) :
    Nonempty (Menu p (fun y => Nonempty (NormalModel pin b M L extra y)) d) := by
  apply P.integral_menu_of_prime_conditions t hp hv c hc hprod hphase hperiod hn hprime
  exact ⟨{
    p := p
    prime := hp
    place := v
    rational := hv
    input := X
    restart := d
    scan := s
    placement := P
    gauge := none
    phase := t
    scalar := c
    nonzero := hc
    product := hprod
    palette := hphase
    period := n
    positive := hn
    periodic := hperiod
    conditions := hprime
    output := rfl }⟩

include hp hv in
theorem integral_gauged_menu_with_model (a : BlockAngles (s := s))
    (c : W → ℂ) (hc : ∀ w, c w ≠ 0) (hprod : ∏ w, c w = d.form.scale)
    (hphase : ∀ w, Local.UnitPalette v L (s.r.labelsAt pin w) (P.gaugedTable (some a) t w))
    (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n) (hn : 0 < n)
    {extra : Set ℂ} (hprime : MenuPrimeConditions D b L extra hn v p) :
    Nonempty (Menu p (fun y => Nonempty (NormalModel pin b M L extra y)) d) := by
  apply P.integral_menu_gauged a t c hc hprod hphase hp hv hperiod hn hprime
  exact ⟨{
    p := p
    prime := hp
    place := v
    rational := hv
    input := X
    restart := d
    scan := s
    placement := P
    gauge := some a
    phase := t
    scalar := c
    nonzero := hc
    product := hprod
    palette := hphase
    period := n
    positive := hn
    periodic := hperiod
    conditions := hprime
    output := rfl }⟩

end Placed
end Holant.Many.Restart.EmpiricalScan
