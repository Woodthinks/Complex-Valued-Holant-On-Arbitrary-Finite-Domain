import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A single algebraic substitution on any finitely generated coefficient ring over the algebraic numbers. It fixes the original alphabet and preserves every polynomial identity at once. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace Holant.Framework.AlgebraicPoint

abbrev K := ↥(algebraicClosure ℚ ℂ)

def ring (t : Set ℂ) := Algebra.adjoin K t

theorem point (t : Set ℂ) (h : t.Finite) : Nonempty (ring t →ₐ[K] K) := by
  let _ : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  let _ : Algebra.FiniteType K (ring t) := Algebra.FiniteType.adjoin_of_finite h
  obtain ⟨I,m⟩ := Ideal.exists_maximal (ring t)
  let _ : I.IsMaximal := m
  let _ := Ideal.Quotient.field I
  let _ := finite_of_finite_type_of_isJacobsonRing K (ring t ⧸ I)
  let u : (ring t ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨u.comp (Ideal.Quotient.mkₐ K I)⟩

structure Place where
  R : Subalgebra K ℂ
  φ : R →ₐ[K] K

def Place.apply (p : Place) : p.R →ₐ[K] ℂ := (IsScalarTower.toAlgHom K K ℂ).comp p.φ

theorem Place.algebraic (p : Place) (x : p.R) : IsAlgebraic ℚ (p.apply x) :=
  mem_algebraicClosure_iff.mp (p.φ x).property

theorem Place.fixed (p : Place) (x : p.R) (h : IsAlgebraic ℚ (x.val)) : p.apply x=x.val := by
  let y : K := ⟨x.val,mem_algebraicClosure_iff.mpr h⟩
  have k : x=algebraMap K p.R y := Subtype.ext rfl
  exact (congrArg p.apply k).trans (p.apply.commutes y)

theorem place {T : Type} [Finite T] (v : T → ℂ) : ∃ p : Place, ∀ x, v x ∈ p.R := by
  obtain ⟨φ⟩ := point _ (Set.finite_range v)
  exact ⟨⟨_,φ⟩,fun x => Algebra.subset_adjoin (Set.mem_range_self x)⟩

end Holant.Framework.AlgebraicPoint
