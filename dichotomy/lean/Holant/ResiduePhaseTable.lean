import Holant.ResiduePhaseDirections
import Holant.ScalarToralShift
import Holant.ResidueTerminalPrimal

/-! The angular table specializes coefficient by coefficient to the actual
terminal ket.  The playback and the physical gauge remain unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration
open Channel.Filtration.ReplayOp
open scoped Classical
variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} (n : NormalModel pin b M L E y)

open Channel.Filtration.Physical (kind)
open Channel.Saturation

theorem gaugedTable_phase (u : ∀ w,Local.Directions (n.scan.r.localDirections w)) (v : W) (x : I v → D) :
    n.placement.gaugedTable n.gauge (n.phase + u) v x =
      (∏ i,angleUnit ((u v i).val (n.scan.r.refined pin (Physical.edge pin v i) (x i)))) *
      n.fitted.table v x := by
  let s := kind pin (n.scan.r.refined pin) v x
  let a := n.fitted.r.multiplier (n.scan.adjusted v) ((n.phase + u) v) s
  let b₀ := n.fitted.r.multiplier (n.scan.adjusted v) (n.phase v) s
  let c := n.fitted.c v / n.fitted.r.c v
  have hc : c ≠ 0 := div_ne_zero (n.fitted.nonzero v) (n.fitted.r.hc v)
  have source := n.fitted.represents v x
  have target := n.fitted.r.paired_chart n.scan.adjusted (n.phase + u)
    n.fitted.c n.restart.aligned n.fitted.preserves v x
  change _ = (c / b₀) * n.fitted.table v x at source
  change _ = (c / a) * n.placement.gaugedTable n.gauge (n.phase + u) v x at target
  have eq : a / b₀ * n.fitted.table v x = n.placement.gaugedTable n.gauge (n.phase + u) v x := by
    calc
      _ = (a / c) * ((c / b₀) * n.fitted.table v x) := by rw [← mul_assoc,div_mul_div_cancel₀ hc]
      _ = (a / c) * ((c / a) * n.placement.gaugedTable n.gauge (n.phase + u) v x) := by
        rw [← source]
        exact congrArg (fun t : ℂ => a / c * t) target
      _ = _ := by
        rw [← mul_assoc,div_mul_div_cancel₀ hc,div_self (show a ≠ 0 from n.fitted.r.multiplier_ne _ _ _),one_mul]
  rw [← eq]
  apply congrArg (· * n.fitted.table v x)
  apply (div_eq_iff (n.fitted.r.multiplier_ne _ _ _)).mpr
  change a = (∏ i,angleUnit ((u v i).val (s i))) * b₀
  have h (i : I v) : (((n.phase + u) v i).val (s i)) =
      (n.phase v i).val (s i) + (u v i).val (s i) := rfl
  simp only [a,b₀,Sites.Toral.multiplier,h,angle_add,Finset.prod_mul_distrib]
  ac_rfl

variable {n} {u : ∀ w,Local.Directions (n.scan.r.localDirections w)}

theorem Angular.table (hu : n.Angular u) (v : W) (x : I v → D) :
    n.place.ReadsScalar (n.placement.gaugedTable n.gauge (n.phase + u) v x)
      (n.place.reduce (n.actualPrimal v x)) := by
  let s := kind pin (n.scan.r.refined pin) v x
  choose a _ha forward angular using fun i : I v => hu v i (s i)
  have table : n.place.ReadsScalar (n.fitted.table v x) (n.place.reduce (n.entry.h v x)) :=
    ⟨n.entry.h v x,rfl,rfl⟩
  have prod₁ := (Place.ReadsScalar.prod Finset.univ (fun i _ => forward i)).mul table
  have prod₂ := (Place.ReadsScalar.prod Finset.univ (fun i _ => angular i)).mul table
  rw [n.gaugedTable_phase]
  have read : n.place.ReadsScalar (complexify n.place n.actualPrimal v x)
      (n.place.reduce (n.actualPrimal v x)) := ⟨n.actualPrimal v x,rfl,rfl⟩
  rw [n.actualPrimal_factors] at read
  rw [read.functional prod₁]
  exact prod₂

end Holant.Many.Restart.EmpiricalScan.NormalModel
