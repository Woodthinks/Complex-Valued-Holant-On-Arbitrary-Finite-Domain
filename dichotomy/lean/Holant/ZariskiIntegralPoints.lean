import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp

/-! Lifting field-valued points along integral maps and prescribing the value
of an integral element by its specialized minimal polynomial. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Module Polynomial

variable {K R A : Type} [Field K] [IsAlgClosed K] [CommRing R] [CommRing A]

theorem exists_point_over_integral (i : R →+* A) (hi : Function.Injective i)
    (hint : i.IsIntegral) (f : R →+* K) (hf : Function.Surjective f) :
    ∃ g : A →+* K, g.comp i = f := by
  let : Algebra R A := i.toAlgebra
  let : Algebra.IsIntegral R A := ⟨hint⟩
  let P := RingHom.ker f
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  have hP : RingHom.ker (algebraMap R A) ≤ P := by
    change RingHom.ker i ≤ P
    rw [(RingHom.injective_iff_ker_eq_bot i).mp hi]
    exact bot_le
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hP
  let m := Ideal.Quotient.mk Q
  have hker : P ≤ RingHom.ker (m.comp i) := by
    intro r hr
    apply RingHom.mem_ker.mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change r ∈ Q.under R
    rwa [hQ]
  let j : K →+* A ⧸ Q := f.liftOfSurjective hf ⟨m.comp i, hker⟩
  have hj : j.comp f = m.comp i := f.liftOfSurjective_comp hf _
  have hjint : j.IsIntegral := RingHom.IsIntegral.tower_top f j (by
    rw [hj]
    exact RingHom.IsIntegral.trans i m hint
      (m.isIntegral_of_surjective Ideal.Quotient.mk_surjective))
  let e := RingEquiv.ofBijective j (IsAlgClosed.ringHom_bijective_of_isIntegral j hjint)
  refine ⟨e.symm.toRingHom.comp m, RingHom.ext fun r => ?_⟩
  change e.symm (m (i r)) = f r
  have hr : e (f r) = m (i r) := DFunLike.congr_fun hj r
  rw [← hr, e.symm_apply_apply]

theorem exists_point_over_minpoly_root [IsDomain R] [IsIntegrallyClosed R]
    [IsDomain A] [Algebra R A] [IsTorsionFree R A] [Algebra.IsIntegral R A]
    (f : R →+* K) (hf : Function.Surjective f) (a : A) (x : K)
    (hx : (minpoly R a).eval₂ f x = 0) :
    ∃ g : A →+* K, g.comp (algebraMap R A) = f ∧ g a = x := by
  let ev : R[X] →ₐ[R] A := aeval a
  let B := ev.range
  let ev' : R[X] →+* B := ev.rangeRestrict.toRingHom
  let i : B →+* A := B.val.toRingHom
  let p : R[X] →+* K := eval₂RingHom f x
  have hker : RingHom.ker ev' ≤ RingHom.ker p := by
    change RingHom.ker ev.rangeRestrict ≤ RingHom.ker p
    rw [AlgHom.ker_rangeRestrict]
    change RingHom.ker (aeval a).toRingHom ≤ RingHom.ker p
    rw [minpoly.ker_eval (Algebra.IsIntegral.isIntegral a)]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hx))
  have hev' : Function.Surjective ev' := ev.rangeRestrict_surjective
  let f' : B →+* K := ev'.liftOfSurjective hev' ⟨p, hker⟩
  have hf' (q : R[X]) : f' (ev' q) = p q :=
    ev'.liftOfSurjective_comp_apply hev' _ q
  have hf'sur : Function.Surjective f' := by
    intro y
    obtain ⟨r, rfl⟩ := hf y
    exact ⟨ev' (C r), by rw [hf']; exact eval₂_C _ _⟩
  have hint : i.IsIntegral := RingHom.IsIntegral.tower_top (algebraMap R B) i
    (show (algebraMap R A).IsIntegral from Algebra.IsIntegral.isIntegral)
  obtain ⟨g, hg⟩ := exists_point_over_integral i Subtype.val_injective hint f' hf'sur
  have hgp (q : R[X]) : g (ev q) = p q :=
    (DFunLike.congr_fun hg (ev' q)).trans (hf' q)
  refine ⟨g, RingHom.ext fun r => ?_, ?_⟩
  · simpa only [ev, p, aeval_C, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
      using hgp (C r)
  · simpa only [ev, p, aeval_X, coe_eval₂RingHom, eval₂_X] using hgp X

theorem minpoly_coeff_zero_ne_zero [IsDomain R] [IsIntegrallyClosed R]
    [IsDomain A] [Algebra R A] [IsTorsionFree R A]
    {a : A} (ha : a ≠ 0) (hi : IsIntegral R a) : (minpoly R a).coeff 0 ≠ 0 := by
  intro he
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr he
  have hq0 : q ≠ 0 := by
    intro hz
    exact (minpoly.ne_zero hi) (by simp [hq, hz])
  have hqa : aeval a q = 0 := by
    have hm : a * aeval a q = 0 := by
      simpa only [hq, map_mul, aeval_X] using minpoly.aeval R a
    exact (mul_eq_zero.mp hm).resolve_left ha
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi hqa) hq0
  rw [hq, Polynomial.natDegree_X_mul hq0] at hle
  omega

theorem aeval_derivative_minpoly_ne_zero [IsDomain R] [IsIntegrallyClosed R] [CharZero R]
    [IsDomain A] [Algebra R A] [IsTorsionFree R A] {a : A} (ha : IsIntegral R a) :
    aeval a (minpoly R a).derivative ≠ 0 := by
  intro hz
  have hpos := (minpoly.natDegree_pos ha).ne'
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd ha hz)
    (Polynomial.derivative_ne_zero.mpr hpos)
  exact (Polynomial.natDegree_derivative_lt hpos).not_ge hle

end Holant.Interpolation
