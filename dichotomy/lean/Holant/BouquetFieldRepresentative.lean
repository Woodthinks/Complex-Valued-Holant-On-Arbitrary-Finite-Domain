import Holant.BouquetGradedClosure
import Holant.ClosedBase
import Holant.ChannelFlagSmithCommon
import Holant.DescentGeometric
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Field automorphisms carry the closed two-loop representative to
the closed representative of the transformed tensor, up to gauge. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Packed
open scoped Classical

variable {K C D : Type} [Field K] [IsAlgClosed K] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] {X Y : Tensor K C D}

theorem below_closed_limit_of_equations
    (h : ∀ p, equations X p → MvPolynomial.eval Y p = 0) (hy : Closed Y) :
    Below X Y := by
  obtain ⟨z,hx,hz⟩ := common_reduction (RingHom.id K) (RingHom.id K) X Y
    le_rfl h
  exact (Relation.ReflTransGen.single hx).tail (orbit_step (hy.below (.single hz)).symm)

end Holant.Channel.Filtration.Packed

namespace Holant.Bouquet
open Channel.Filtration Matrix
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

private def unitsOfGauge (g : Gauge D) : (Matrix D D ℂ)ˣ where
  val := Matrix.of g.direct
  inv := (Matrix.of g.dual)ᵀ
  val_inv := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact g.pair' i j
  inv_val := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Matrix.transpose_apply, Matrix.of_apply, mul_comm, eq_comm] using g.pair j i

def gaugeOfUnits (u : (Matrix D D ℂ)ˣ) : Gauge D where
  direct := u.val
  dual := u.invᵀ
  pair i j := by
    have h := congrArg (fun M : Matrix D D ℂ => M j i) u.inv_val
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_comm, eq_comm] using h
  pair' i j := by
    have h := congrArg (fun M : Matrix D D ℂ => M i j) u.val_inv
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

omit [Nonempty D] in
theorem act_gaugeOfUnits (g : Physical.Group ℂ Bool D) (T : Four D) :
    Gauge.act (fun i => gaugeOfUnits (g i)) T = Packed.act g T := by
  funext x
  unfold Gauge.act Packed.act
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm]
  congr 1

omit [Nonempty D] in
private theorem act_unitsOfGauge (g : Bool → Gauge D) (T : Four D) :
    Packed.act (fun i => unitsOfGauge (g i)) T = Gauge.act g T := by
  have h : (fun i => gaugeOfUnits (unitsOfGauge (g i))) = g := by
    funext i
    cases g i
    rfl
  exact (act_gaugeOfUnits _ T).symm.trans (congrArg (fun x => Gauge.act x T) h)

theorem minimizer_below (T : Four D) : Packed.Below T (Gauge.minimizer T) := by
  apply Packed.below_closed_limit_of_equations _ (graded_closed_of_balanced (Gauge.minimizer_balanced T))
  intro p h
  have hc : IsClosed {U : Four D | MvPolynomial.eval U p = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  apply closure_minimal _ hc (Gauge.minimizer_mem T)
  rintro _ ⟨g,rfl⟩
  change MvPolynomial.eval (Gauge.act g T) p = 0
  rw [← act_unitsOfGauge]
  exact h _

theorem minimizer_map_orbit (σ : ℂ ≃+* ℂ) (T : Four D) :
    Packed.Orbit (σ ∘ Gauge.minimizer T) (Gauge.minimizer (σ ∘ T)) := by
  exact Packed.unique (Packed.below_lift σ.toRingHom (minimizer_below T))
    (minimizer_below (σ ∘ T))
    ((graded_closed_of_balanced (Gauge.minimizer_balanced T)).enlarge σ.toRingHom)
    (graded_closed_of_balanced (Gauge.minimizer_balanced _))

end Holant.Bouquet
