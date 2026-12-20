import Holant.ScalarBookWeightReads
import Holant.ResidueRegisteredKinds

/-! The input's toral change separates into integral unit factors on
the final numerical slots. On a retained slot the factor is one. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Descent.Place
open Channel.Filtration.ReplayOp

variable {k : Type} [Field k] (v : Place k)

def unitLift {a : ℂ} (h : Good v a) : v.Aˣ where
  val := ⟨a,(v.A.valuation_le_one_iff _).mp h.le⟩
  inv := ⟨a⁻¹,(v.A.valuation_le_one_iff _).mp h.inv.le⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ h.ne)
  inv_val := Subtype.ext (inv_mul_cancel₀ h.ne)

theorem unitLift_apply {a : ℂ} (h : Good v a) :
    v.A.subtype (v.unitLift h).val = a := rfl

end Holant.Descent.Place

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration
open Channel.Filtration.ReplayOp
open scoped Classical
variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} (n : NormalModel pin b M L E y)

def nativeFactor (p : Σ w,I w) (l : D) : ℂ :=
  n.scanIncidenceFactor p.1 p.2 l * Sites.Toral.quarter (spectra D b) ((n.scan.z p.1 p.2).val l)

theorem nativeFactor_good (p : Σ w,I w) (l : D) : Good n.place (n.nativeFactor p l) :=
  (n.scanIncidenceFactor_good p.1 p.2 l).mul (Sites.Toral.quarter_good n.place
    (fun a ha => n.conditions.spectral a (.inl (.inl ha))) ((n.scan.z p.1 p.2).val l))

def nativeMagnitude (p : Σ w,I w) : n.scan.r.directions p :=
  let _ : CharP k n.p := n.characteristic
  let norm : Local.Directions (n.scan.r.localDirections p.1) := n.fitted.normalizedDirections n.prime p.1
  ((1/2 : ℝ) • (norm - n.scan.adjusted p.1)) p.2

theorem nativeFactor_formula (p : Σ w,I w) (l : D) :
    n.nativeFactor p l = (Real.exp ((n.nativeMagnitude p).val l) : ℂ) *
      angleUnit (-((n.phase p.1 p.2).val l)) := by
  let _ : CharP k n.p := n.characteristic
  have quarter := Sites.Toral.quarter_good n.place
    (fun a ha => n.conditions.spectral a (.inl (.inl ha))) ((n.scan.z p.1 p.2).val l)
  rw [nativeFactor,scanIncidenceFactor,div_mul_cancel₀ _ quarter.ne,Fitted.incidenceFactor,
    _root_.mul_inv_rev,PhaseFlow.angle_neg]
  simp only [Complex.ofReal_exp,← Complex.exp_neg]
  rw [← mul_assoc,← Complex.exp_add,← sub_eq_add_neg]
  refine congrArg (fun a => Complex.exp a * (angleUnit ((n.phase p.1 p.2).val l))⁻¹) ?_
  change (↑((1/2 : ℝ) * (n.fitted.normalizedDirections n.prime p.1 p.2).val l) : ℂ) -
      ↑((1/2 : ℝ) * (n.scan.adjusted p.1 p.2).val l) =
    ↑((1/2 : ℝ) * ((n.fitted.normalizedDirections n.prime p.1 p.2).val l -
      (n.scan.adjusted p.1 p.2).val l))
  push_cast
  ring

theorem actualPrimal_factors (v : W) (x : I v → D) :
    complexify n.place n.actualPrimal v x =
      (∏ i,n.nativeFactor ⟨v,i⟩ (n.scan.r.refined pin (Physical.edge pin v i) (x i))) * n.fitted.table v x := by
  change ((∏ i,n.scanIncidenceUnit v i (n.scan.r.refined pin (Physical.edge pin v i) (x i)) :
    n.place.A) : ℂ) * (n.scan.r.quarterFactor n.scan.z (spectra D b) v
      (Physical.kind pin (n.scan.r.refined pin) v x) * n.fitted.table v x) = _
  rw [show ((∏ i,n.scanIncidenceUnit v i (n.scan.r.refined pin (Physical.edge pin v i) (x i)) :
    n.place.A) : ℂ) = ∏ i,n.scanIncidenceFactor v i (n.scan.r.refined pin (Physical.edge pin v i) (x i))
    from map_prod n.place.A.subtype _ _,← mul_assoc, Sites.Toral.quarterFactor,← Finset.prod_mul_distrib]
  rfl

end Holant.Many.Restart.EmpiricalScan.NormalModel
