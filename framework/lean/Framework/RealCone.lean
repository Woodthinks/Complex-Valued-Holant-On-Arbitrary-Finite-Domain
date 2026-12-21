import Framework.Saturated
import Mathlib.Topology.Instances.Matrix

/-! Real points of the complex interpolation cone. The topology in
this file is the ordinary Euclidean topology. A real coefficient is
never reduced modulo a prime. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Framework.Euclidean
open Matrix Rows Holant.Interpolation
variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : Submonoid (Matrix D D ℝ)} {A : Matrix D D ℝ}

structure Closed (S : Submonoid (Matrix D D ℝ)) : Prop where
  scale : ∀ M ∈ S, ∀ a : ℝ, a • M ∈ S
  tr : ∀ M ∈ S, Mᵀ ∈ S
  closed : IsClosed (S : Set (Matrix D D ℝ))

def points (S : Submonoid (Matrix D D ℂ)) : Submonoid (Matrix D D ℝ) :=
  S.comap Complex.ofRealHom.mapMatrix.toMonoidHom

theorem mem_points {T : Submonoid (Matrix D D ℂ)} :
    A ∈ points T ↔ A.map Complex.ofRealHom ∈ T := Iff.rfl

theorem closed_points {T : Submonoid (Matrix D D ℂ)}
    (h : Rows.Saturated T) (t : ∀ M ∈ T, Mᵀ ∈ T) : Closed (points T) where
  scale M m a := by
    apply mem_points.mpr
    have e : (a • M).map Complex.ofRealHom = (a : ℂ) • M.map Complex.ofRealHom := by
      ext i j
      simp [smul_eq_mul]
    rw [e]
    exact h.smul (mem_points.mp m) _
  tr M m := t _ m
  closed := by
    let f := fun M : Matrix D D ℝ => tab (M.map Complex.ofRealHom)
    have cf : Continuous f := continuous_pi fun ⟨i,j⟩ =>
      Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
    exact h.closed.preimage cf

theorem inverse {T : Submonoid (Matrix D D ℂ)} (h : Rows.Saturated T)
    (m : A ∈ points T) (u : IsUnit A) : A⁻¹ ∈ points T := by
  obtain ⟨v,rfl⟩ := u
  let f : Matrix D D ℝ →+* Matrix D D ℂ := Complex.ofRealHom.mapMatrix
  have k := Rows.closed_inv (Units.map f.toMonoidHom v)
    (S := T) (Rows.include_unit ⟨mem_points.mp m,v.isUnit.map f⟩)
  rw [← Matrix.coe_units_inv]
  exact h (boundary_total k)

theorem closed_total {T : Submonoid (Matrix D D ℂ)}
    (t : ∀ M ∈ T, Mᵀ ∈ T) : Closed (points (total T)) :=
  closed_points (total_saturated _) (fun _ => transpose_total t)

end Holant.Framework.Euclidean
