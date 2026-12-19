import Holant.ResidueEmpiricalCoordinates
import Holant.MachineScanToralGates
import Holant.ScalarUnwind

/-! The integral incidence correction acts on active columns by the
original positive and angular directions of the empirical torus. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Cook.Directed Channel Channel.Filtration Descent
open Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L extra y)

private theorem exp_correction (a t w z : ℝ) :
    (Real.exp ((1/2 : ℝ) * a) : ℂ) *
      (angleUnit t * (Real.exp ((1/2 : ℝ) * (w - (1/2 : ℝ) * z)) : ℂ))⁻¹ /
      (Real.exp (z / 4) : ℂ) =
    (Real.exp ((1/2 : ℝ) * (a - w)) : ℂ) * angleUnit (-t) := by
  rw [PhaseFlow.angle_neg,div_eq_mul_inv,_root_.mul_inv_rev]
  simp only [Complex.ofReal_exp,← Complex.exp_neg]
  calc
    _ = (Complex.exp ↑((1/2 : ℝ) * a) *
        Complex.exp (-↑((1/2 : ℝ) * (w - (1/2 : ℝ) * z))) *
        Complex.exp (-↑(z / 4))) * (angleUnit t)⁻¹ := by ac_rfl
    _ = _ := by
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 2
      push_cast
      ring

def incidenceMagnitude (p : Σ w,I w) : n.scan.r.AxisAngle p :=
  let _ : CharP k n.p := n.characteristic
  let normal : Local.Directions (n.scan.r.localDirections p.1) :=
    n.fitted.normalizedDirections n.prime p.1
  let dir := ((1/2 : ℝ) • (normal - n.scan.w p.1)) p.2
  ⟨dir.val ∘ n.scan.r.a p,dir.property⟩

def incidenceAngle (p : Σ w,I w) : n.scan.r.AxisAngle p :=
  ⟨n.scan.r.angles (-n.phase p.1) p.2,(-n.phase p.1 p.2).property⟩

theorem incidenceFactor_code (p : Σ w,I w) (j : n.restart.sites.Kept p) :
    n.scanIncidenceFactor p.1 p.2
      (n.scan.r.refined pin (pin p).1 (n.restart.sites.code p j)) =
    (Real.exp ((n.incidenceMagnitude p).val j) : ℂ) * angleUnit ((n.incidenceAngle p).val j) := by
  let _ : CharP k n.p := n.characteristic
  rw [n.scan.r.refined_code n.restart.aligned,scanIncidenceFactor,Fitted.incidenceFactor,
    Sites.Toral.quarter,ite_eq_left (n.scan.spectral p.1 p.2 j)]
  let q := n.scan.r.a p j
  change (Real.exp ((1/2 : ℝ) * (n.fitted.normalizedDirections n.prime p.1 p.2).val q) : ℂ) *
    (angleUnit ((n.phase p.1 p.2).val q) *
      (Real.exp ((1/2 : ℝ) * ((n.scan.w p.1 p.2).val q -
        (1/2 : ℝ) * (n.scan.z p.1 p.2).val q)) : ℂ))⁻¹ /
    (Real.exp ((n.scan.z p.1 p.2).val q / 4) : ℂ) =
    (Real.exp ((1/2 : ℝ) * ((n.fitted.normalizedDirections n.prime p.1 p.2).val q -
      (n.scan.w p.1 p.2).val q)) : ℂ) * angleUnit (-((n.phase p.1 p.2).val q))
  exact exp_correction _ _ _ _

def integralIncidence (p : Σ w,I w) : Matrix D D n.place.A :=
  Matrix.diagonal fun x => n.scanIncidenceUnit p.1 p.2 (n.scan.r.refined pin (pin p).1 x)

def complexIncidence (p : Σ w,I w) : Channel.Op D :=
  Matrix.diagonal fun x => n.scanIncidenceFactor p.1 p.2 (n.scan.r.refined pin (pin p).1 x)

theorem integralIncidence_complex (p : Σ w,I w) :
    (n.integralIncidence p).map n.place.A.subtype = n.complexIncidence p := by
  ext x z
  by_cases e : x = z <;> simp [integralIncidence,complexIncidence,scanIncidenceUnit,e]

theorem integralIncidence_reduce (p : Σ w,I w) :
    (n.integralIncidence p).map n.place.reduce = (n.empiricalGauge p.1 p.2).val := by
  ext x z
  by_cases e : x = z <;> simp [integralIncidence,empiricalGauge,Smith.diagUnit,Physical.edge,e]

end Holant.Many.Restart.EmpiricalScan.NormalModel

