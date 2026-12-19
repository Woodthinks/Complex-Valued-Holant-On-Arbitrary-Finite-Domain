import Holant.ResidueMagnitudeModel
import Holant.ChannelFlagSaturatedFormula
import Holant.ChannelFlagSaturatedAct

/-! Integral lifts in the coordinates used by the empirical scan.
The fourth-root correction is restored by units from the protected
spectrum, and phases can be moved away from the port being probed. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Cook.Directed Channel.Filtration Descent
open Channel.Filtration.Physical (Input kind)
open Channel.Filtration.ReplayOp
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L extra y)

theorem quarter_good (w : W) (x : I w → D) :
    Good n.place (n.scan.r.quarterFactor n.scan.z (spectra D b) w x) ∧
      Good n.place (star (n.scan.r.quarterFactor n.scan.z (spectra D b) w x)) :=
  n.scan.r.quarterFactor_good n.scan.z n.place (fun u hu => n.conditions.spectral u (.inl (.inl hu))) w x

def quarterAt (w : W) (x : I w → D) : n.place.A :=
  let t := kind pin (n.scan.r.refined pin) w x
  ⟨n.scan.r.quarterFactor n.scan.z (spectra D b) w t,
    (n.place.A.valuation_le_one_iff _).mp (n.quarter_good w t).1.le⟩

theorem quarterAt_star (w : W) (x : I w → D) :
    star (n.quarterAt w x : ℂ) = n.quarterAt w x := by
  change star (n.scan.r.quarterFactor n.scan.z (spectra D b) w (kind pin (n.scan.r.refined pin) w x)) = _
  simp only [Sites.Toral.quarterFactor,star_prod,Sites.Toral.quarter_star,quarterAt]

def empiricalPrimal : Input n.place.A D I :=
  fun w x => n.quarterAt w x * n.entry.h w x

def empiricalDual : Input n.place.A D I :=
  fun w x => n.quarterAt w x * n.entry.dual w x

theorem empiricalDual_eq (w : W) :
    complexify n.place n.empiricalDual w = star (complexify n.place n.empiricalPrimal w) := by
  funext x
  have h := congrFun (n.entry.opposite w) x
  change (n.entry.dual w x : ℂ) = star (n.entry.h w x : ℂ) at h
  change (n.quarterAt w x : ℂ) * n.entry.dual w x =
    star ((n.quarterAt w x : ℂ) * n.entry.h w x)
  rw [star_mul,n.quarterAt_star,h,mul_comm]

theorem empiricalPrimal_eq :
    complexify n.place n.empiricalPrimal =
      Many.Local.act pin n.fitted.u (n.restart.sites.pad (n.scan.r.coordinatesAt n.scan.w n.phase)) := by
  have h := (n.scan.r.quarter_chart n.scan.z n.scan.w n.phase
    n.restart.aligned n.scan.spectral).act n.fitted.preserves
  funext w x
  exact (h w x).symm

theorem empirical_spin :
    ∃ U : (Σ w,I w) → Channel.Op D, (∀ p,(U p)ᴴ * U p = 1) ∧
      (∀ p q,pin q = ((pin p).1,!(pin p).2) → U q = (U p)ᴴᵀ) ∧
      (∀ p, U p * n.restart.sites.rotated n.scan.r.Q p =
        Sites.matrixAtPort pin n.fitted.u p * n.restart.sites.codeMatrix p) ∧
      ∀ w, Spin.M U w *ᵥ n.scan.r.updated n.scan.w n.phase w =
        complexify n.place n.empiricalPrimal w := by
  obtain ⟨U,iso,paired,cols,eq⟩ := n.scan.r.spin_chart pin n.scan.w n.phase rfl (fun _ => rfl)
    n.fitted.u n.fitted.unitary
  exact ⟨U,iso,paired,cols,fun w => (eq w).trans (congrFun n.empiricalPrimal_eq w).symm⟩

end Holant.Many.Restart.EmpiricalScan.NormalModel
