import Holant.ZariskiNormalization

/-! A finite normalization together with the polynomial representatives for
its base coordinates. Its specialized minimal polynomials describe values of
ordinary polynomial functions at a point in a fiber. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Module Polynomial

variable {I J : Type}

structure AffineNormalization (L : Ideal (MvPolynomial I ℂ)) (J : Type) where
  map : MvPolynomial J ℂ →ₐ[ℂ] (MvPolynomial I ℂ ⧸ L)
  injective : Function.Injective map
  integral : map.IsIntegral
  reps : J → MvPolynomial I ℂ
  reps_eq : ∀ j, Ideal.Quotient.mkₐ ℂ L (reps j) = map (MvPolynomial.X j)

namespace AffineNormalization

variable {L : Ideal (MvPolynomial I ℂ)} (N : AffineNormalization L J)

def base (w : I → ℂ) (j : J) : ℂ := MvPolynomial.eval w (N.reps j)

theorem continuous_base : Continuous N.base :=
  continuous_pi fun j => MvPolynomial.continuous_eval (N.reps j)

def polynomial (p : MvPolynomial I ℂ) : Polynomial (MvPolynomial J ℂ) :=
  let : Algebra (MvPolynomial J ℂ) (MvPolynomial I ℂ ⧸ L) := N.map.toRingHom.toAlgebra
  minpoly (MvPolynomial J ℂ) (Ideal.Quotient.mkₐ ℂ L p)

private theorem eval_base_restrict {w : I → ℂ} (hw : w ∈ idealPoints L) :
    (idealPointEval hw).toRingHom.comp N.map.toRingHom = MvPolynomial.eval (N.base w) := by
  change ((idealPointEval hw).comp N.map).toRingHom = MvPolynomial.eval (N.base w)
  have he : (idealPointEval hw).comp N.map = MvPolynomial.aeval (N.base w) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, ← N.reps_eq j, idealPointEval_quotient, MvPolynomial.aeval_X, base]
  exact congrArg AlgHom.toRingHom he

theorem polynomial_monic (p : MvPolynomial I ℂ) : (N.polynomial p).Monic :=
  let : Algebra (MvPolynomial J ℂ) (MvPolynomial I ℂ ⧸ L) := N.map.toRingHom.toAlgebra
  minpoly.monic (N.integral (Ideal.Quotient.mkₐ ℂ L p))

theorem polynomial_root (p : MvPolynomial I ℂ) {w : I → ℂ} (hw : w ∈ idealPoints L) :
    (N.polynomial p).eval₂ (MvPolynomial.eval (N.base w)) (MvPolynomial.eval w p) = 0 := by
  let : Algebra (MvPolynomial J ℂ) (MvPolynomial I ℂ ⧸ L) := N.map.toRingHom.toAlgebra
  have he := Polynomial.hom_eval₂ (N.polynomial p) N.map.toRingHom
    (idealPointEval hw).toRingHom (Ideal.Quotient.mkₐ ℂ L p)
  rw [N.eval_base_restrict hw] at he
  change idealPointEval hw ((N.polynomial p).eval₂ N.map.toRingHom (Ideal.Quotient.mkₐ ℂ L p)) =
    (N.polynomial p).eval₂ (MvPolynomial.eval (N.base w)) (MvPolynomial.eval w p) at he
  have hz : (N.polynomial p).eval₂ N.map.toRingHom (Ideal.Quotient.mkₐ ℂ L p) = 0 :=
    minpoly.aeval _ _
  exact he.symm.trans (by rw [hz, map_zero])

variable [L.IsPrime]

theorem exists_lift_of_root (p : MvPolynomial I ℂ) (y : J → ℂ) (z : ℂ)
    (hz : (N.polynomial p).eval₂ (MvPolynomial.eval y) z = 0) :
    ∃ w ∈ idealPoints L, N.base w = y ∧ MvPolynomial.eval w p = z := by
  let A := MvPolynomial I ℂ ⧸ L
  let B := MvPolynomial J ℂ
  let q : MvPolynomial I ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ L
  let : Algebra B A := N.map.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨N.integral⟩
  let : IsTorsionFree B A := isTorsionFree_iff_algebraMap_injective.mpr N.injective
  have hsur : Function.Surjective (MvPolynomial.eval y) := fun c => ⟨MvPolynomial.C c, by simp⟩
  obtain ⟨ψ, hψg, hψp⟩ :=
    exists_point_over_minpoly_root (MvPolynomial.eval y) hsur (q p) z hz
  let φ : A →ₐ[ℂ] ℂ := { ψ with
    commutes' := fun c => by
      change ψ (algebraMap ℂ A c) = c
      rw [← N.map.commutes c]
      exact (DFunLike.congr_fun hψg (MvPolynomial.C c)).trans (MvPolynomial.eval_C _) }
  let w (i : I) : ℂ := ψ (q (MvPolynomial.X i))
  have heval (a : MvPolynomial I ℂ) : ψ (q a) = MvPolynomial.eval w a :=
    DFunLike.congr_fun (MvPolynomial.aeval_unique (φ.comp q)) a
  have hw : w ∈ idealPoints L := by
    intro a ha
    rw [← heval]
    change ψ (Ideal.Quotient.mk L a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  refine ⟨w, hw, funext fun j => ?_, (heval p).symm.trans hψp⟩
  change MvPolynomial.eval w (N.reps j) = y j
  rw [← heval, show q (N.reps j) = N.map (MvPolynomial.X j) from N.reps_eq j]
  exact (DFunLike.congr_fun hψg (MvPolynomial.X j)).trans (MvPolynomial.eval_X _)

theorem polynomial_coeff_zero_ne_zero {p : MvPolynomial I ℂ} (hp : p ∉ L) :
    (N.polynomial p).coeff 0 ≠ 0 := by
  let B := MvPolynomial J ℂ
  let A := MvPolynomial I ℂ ⧸ L
  let : Algebra B A := N.map.toRingHom.toAlgebra
  let : IsTorsionFree B A := isTorsionFree_iff_algebraMap_injective.mpr N.injective
  exact minpoly_coeff_zero_ne_zero (fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h))
    (N.integral (Ideal.Quotient.mkₐ ℂ L p))

theorem exists_derivative_polynomial (p : MvPolynomial I ℂ) :
    ∃ q : MvPolynomial I ℂ, q ∉ L ∧ ∀ w ∈ idealPoints L,
      (N.polynomial p).derivative.eval₂ (MvPolynomial.eval (N.base w)) (MvPolynomial.eval w p) =
        MvPolynomial.eval w q := by
  let B := MvPolynomial J ℂ
  let A := MvPolynomial I ℂ ⧸ L
  let q₀ : MvPolynomial I ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ L
  let : Algebra B A := N.map.toRingHom.toAlgebra
  let : IsTorsionFree B A := isTorsionFree_iff_algebraMap_injective.mpr N.injective
  let a := aeval (q₀ p) (N.polynomial p).derivative
  have ha : a ≠ 0 := aeval_derivative_minpoly_ne_zero (N.integral (q₀ p))
  obtain ⟨q, hq⟩ := Ideal.Quotient.mkₐ_surjective ℂ L a
  have hq0 : q ∉ L := fun h => ha (hq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨q, hq0, fun w hw => ?_⟩
  have he := Polynomial.hom_eval₂ (N.polynomial p).derivative N.map.toRingHom
    (idealPointEval hw).toRingHom (q₀ p)
  rw [N.eval_base_restrict hw] at he
  change idealPointEval hw a =
    (N.polynomial p).derivative.eval₂ (MvPolynomial.eval (N.base w)) (MvPolynomial.eval w p) at he
  rw [← he]
  rw [← hq, idealPointEval_quotient]

end AffineNormalization
end Holant.Interpolation
