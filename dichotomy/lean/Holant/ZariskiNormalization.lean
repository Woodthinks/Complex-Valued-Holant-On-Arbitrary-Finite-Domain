import Holant.ZariskiFiniteMap
import Holant.ZariskiIntegralPoints
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Euclidean density of principal open subsets of an irreducible complex
affine algebraic set, by Noether normalization. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Module Polynomial Set

variable {I : Type} [Fintype I]

omit [Fintype I] in
def idealPoints (L : Ideal (MvPolynomial I ℂ)) : Set (I → ℂ) :=
  {x | ∀ p ∈ L, MvPolynomial.eval x p = 0}

omit [Fintype I] in
theorem idealPoints_closed (L : Ideal (MvPolynomial I ℂ)) :
    IsClosed (idealPoints L) := by
  have h : idealPoints L = ⋂ p : L, {x | MvPolynomial.eval x p.val = 0} := by
    ext x
    simp only [idealPoints, mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [h]
  exact isClosed_iInter fun p => isClosed_eq (MvPolynomial.continuous_eval p.val) continuous_const

omit [Fintype I] in
def idealPointEval {L : Ideal (MvPolynomial I ℂ)} {x : I → ℂ}
    (hx : x ∈ idealPoints L) : (MvPolynomial I ℂ ⧸ L) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ L (MvPolynomial.aeval x) hx

omit [Fintype I] in
theorem idealPointEval_quotient {L : Ideal (MvPolynomial I ℂ)} {x : I → ℂ}
    (hx : x ∈ idealPoints L) (p : MvPolynomial I ℂ) :
    idealPointEval hx (Ideal.Quotient.mkₐ ℂ L p) = MvPolynomial.eval x p := rfl

set_option maxHeartbeats 1300000 in
/-- If a polynomial is nonzero in the prime coordinate quotient, the
points at which it is nonzero are Euclidean dense in the corresponding variety. -/
theorem mem_closure_idealPoints_nonzero {L : Ideal (MvPolynomial I ℂ)} [L.IsPrime]
    {p : MvPolynomial I ℂ} (hp : p ∉ L) {x : I → ℂ} (hx : x ∈ idealPoints L) :
    x ∈ closure {w | w ∈ idealPoints L ∧ MvPolynomial.eval w p ≠ 0} := by
  let A := MvPolynomial I ℂ ⧸ L
  let q : MvPolynomial I ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ L
  obtain ⟨d, g, hginj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin d) ℂ
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hint⟩
  let : IsTorsionFree B A := isTorsionFree_iff_algebraMap_injective.mpr hginj
  choose reps hreps using fun j : Fin d => Ideal.Quotient.mkₐ_surjective ℂ L (g (MvPolynomial.X j))
  let f (w : I → ℂ) (j : Fin d) : ℂ := MvPolynomial.eval w (reps j)
  have hf : Continuous f := continuous_pi fun j => MvPolynomial.continuous_eval (reps j)
  have hrestrict (w : I → ℂ) (hw : w ∈ idealPoints L) :
      (idealPointEval hw).toRingHom.comp (algebraMap B A) = MvPolynomial.eval (f w) := by
    change ((idealPointEval hw).comp g).toRingHom = MvPolynomial.eval (f w)
    have he : (idealPointEval hw).comp g = MvPolynomial.aeval (f w) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, ← hreps j, idealPointEval_quotient, MvPolynomial.aeval_X]
    exact congrArg AlgHom.toRingHom he
  have hrelation (a : A) (w : I → ℂ) (hw : w ∈ idealPoints L) :
      (minpoly B a).eval₂ (MvPolynomial.eval (f w)) (idealPointEval hw a) = 0 := by
    have he := Polynomial.hom_eval₂ (minpoly B a) (algebraMap B A) (idealPointEval hw).toRingHom a
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero, hrestrict w hw] at he
    exact he.symm
  let coordinates (i : I) : Polynomial B := minpoly B (q (MvPolynomial.X i))
  have hcoordMonic (i : I) : (coordinates i).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hcoords (w : I → ℂ) (hw : w ∈ idealPoints L) (i : I) :
      (coordinates i).eval₂ (MvPolynomial.eval (f w)) (w i) = 0 := by
    have he : idealPointEval hw (q (MvPolynomial.X i)) = w i :=
      (idealPointEval_quotient hw _).trans (MvPolynomial.eval_X _)
    rw [← he]
    exact hrelation (q (MvPolynomial.X i)) w hw
  obtain ⟨sep, hsep⟩ := exists_polynomial_separator_of_specialization f coordinates hcoordMonic hcoords x
  let P : Polynomial B := minpoly B (q sep)
  let b (w : I → ℂ) : ℂ := MvPolynomial.eval w sep
  have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hroot : P.eval₂ (MvPolynomial.eval (f x)) (b x) = 0 := by
    have he : idealPointEval hx (q sep) = b x := idealPointEval_quotient hx _
    rw [← he]
    exact hrelation (q sep) x hx
  have hlift (y : Fin d → ℂ) (z : ℂ) (hz : P.eval₂ (MvPolynomial.eval y) z = 0) :
      ∃ w ∈ idealPoints L, f w = y ∧ b w = z := by
    have hsur : Function.Surjective (MvPolynomial.eval y) := fun c => ⟨MvPolynomial.C c, by simp⟩
    obtain ⟨ψ, hψg, hψsep⟩ :=
      exists_point_over_minpoly_root (MvPolynomial.eval y) hsur (q sep) z hz
    let φ : A →ₐ[ℂ] ℂ := { ψ with
      commutes' := fun c => by
        change ψ (algebraMap ℂ A c) = c
        rw [← g.commutes c]
        exact (DFunLike.congr_fun hψg (MvPolynomial.C c)).trans (MvPolynomial.eval_C _) }
    let w (i : I) : ℂ := ψ (q (MvPolynomial.X i))
    have heval (r : MvPolynomial I ℂ) : ψ (q r) = MvPolynomial.eval w r :=
      DFunLike.congr_fun (MvPolynomial.aeval_unique (φ.comp q)) r
    have hw : w ∈ idealPoints L := by
      intro r hr
      rw [← heval]
      change ψ (Ideal.Quotient.mk L r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
    refine ⟨w, hw, funext fun j => ?_, ?_⟩
    · change MvPolynomial.eval w (reps j) = y j
      rw [← heval, show q (reps j) = g (MvPolynomial.X j) from hreps j]
      exact (DFunLike.congr_fun hψg (MvPolynomial.X j)).trans (MvPolynomial.eval_X _)
    · exact (heval sep).symm.trans hψsep
  have hpq : q p ≠ 0 := fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let c := (minpoly B (q p)).coeff 0
  have hc : c ≠ 0 := minpoly_coeff_zero_ne_zero hpq (Algebra.IsIntegral.isIntegral _)
  have hcnonzero : ∃ y, MvPolynomial.eval y c ≠ 0 := by
    by_contra! h
    exact hc (MvPolynomial.funext fun y => (h y).trans (map_zero _).symm)
  have hd : Dense {y | MvPolynomial.eval y c ≠ 0} :=
    Regular.dense_nonzero ⟨c, fun _ => rfl⟩ hcnonzero
  have hxcl := mem_closure_of_finite_specialization (idealPoints_closed L) hf coordinates
    hcoordMonic hcoords (MvPolynomial.continuous_eval sep) hP hroot hlift hsep (hd (f x))
  apply closure_mono _ hxcl
  intro w hw
  refine ⟨hw.1, fun hz => hw.2 ?_⟩
  have he := hrelation (q p) w hw.1
  rw [show idealPointEval hw.1 (q p) = 0 from (idealPointEval_quotient _ _).trans hz,
    Polynomial.eval₂_at_zero] at he
  exact he

end Holant.Interpolation
