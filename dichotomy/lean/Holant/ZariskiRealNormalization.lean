import Holant.ZariskiRealCoefficients
import Mathlib.RingTheory.NoetherNormalization

/-! Noether normalization by polynomials with real coefficients on a
real-dense prime affine component. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Interpolation
open MvPolynomial

variable {I : Type} [Fintype I]
  (P : Ideal (MvPolynomial I ℂ)) [P.IsPrime]

private theorem conjugatePoly_realCoeff {J : Type} (u : MvPolynomial J ℝ) :
    conjugatePoly (realCoeff u) = realCoeff u := by
  ext m
  simp only [conjugatePoly, realCoeff, coeff_map]
  exact Complex.conj_ofReal _

theorem exists_real_normalization
    (hreal : ∀ p ∉ P, ∃ x ∈ realSlice (idealPoints P), MvPolynomial.eval x p ≠ 0) :
    ∃ (d : ℕ) (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] (MvPolynomial I ℂ ⧸ P))
      (reps : Fin d → MvPolynomial I ℝ), Function.Injective g ∧ g.IsIntegral ∧
      ∀ j, Ideal.Quotient.mkₐ ℂ P (realCoeff (reps j)) = g (MvPolynomial.X j) := by
  let L := P.comap (realCoeff (I := I))
  let AR := MvPolynomial I ℝ ⧸ L
  let AC := MvPolynomial I ℂ ⧸ P
  let qR := Ideal.Quotient.mkₐ ℝ L
  let qC := Ideal.Quotient.mkₐ ℂ P
  let : L.IsPrime := Ideal.IsPrime.comap realCoeff
  let lift : AR →+* AC := Ideal.Quotient.lift L (qC.toRingHom.comp realCoeff)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (show realCoeff a ∈ P from ha))
  have hlift (a : MvPolynomial I ℝ) : lift (qR a) = qC (realCoeff a) := rfl
  have hLiftInj : Function.Injective lift := by
    apply (injective_iff_map_eq_zero lift).mpr
    intro z hz
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ L z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show realCoeff a ∈ P from
      Ideal.Quotient.eq_zero_iff_mem.mp ((hlift a).symm.trans hz))
  obtain ⟨d, gR, hgR, hIR⟩ := exists_integral_inj_algHom_of_fg ℝ AR
  choose r hr using fun j : Fin d => Ideal.Quotient.mkₐ_surjective ℝ L (gR (X j))
  let gC : MvPolynomial (Fin d) ℂ →ₐ[ℂ] AC := aeval fun j => qC (realCoeff (r j))
  have hC (j : Fin d) : gC (X j) = qC (realCoeff (r j)) := aeval_X _ _
  have comm : gC.toRingHom.comp realCoeff = lift.comp gR.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change gC (realCoeff (C c)) = lift (gR (C c))
      have e : gR (C c) = qR (C c) := (gR.commutes c).trans (qR.commutes c).symm
      rw [e,hlift]
      simp only [realCoeff, map_C]
      exact (gC.commutes (c : ℂ)).trans (qC.commutes (c : ℂ)).symm
    · intro j
      change gC (realCoeff (X j)) = lift (gR (X j))
      rw [realCoeff, map_X, hC, ← hr j, hlift]
  have comm_eval (p : MvPolynomial (Fin d) ℝ) : gC (realCoeff p) = lift (gR p) :=
    DFunLike.congr_fun comm p
  let conjQ : AC →+* AC := Ideal.Quotient.lift P (qC.toRingHom.comp (MvPolynomial.map Complex.conjAe.toRingHom))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (conjugatePoly_mem_of_real_dense hreal ha))
  have hconj (a : MvPolynomial I ℂ) : conjQ (qC a) = qC (conjugatePoly a) := rfl
  have hconst (a : ℂ) : gC (C a) = qC (C a) := (gC.commutes a).trans (qC.commutes a).symm
  have comm_conj : conjQ.comp gC.toRingHom = gC.toRingHom.comp (MvPolynomial.map Complex.conjAe.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change conjQ (gC (C c)) = gC (conjugatePoly (C c))
      rw [hconst c, hconj]
      simp only [conjugatePoly, map_C]
      exact (hconst _).symm
    · intro j
      change conjQ (gC (X j)) = gC (conjugatePoly (X j))
      rw [conjugatePoly, map_X, hC, hconj, conjugatePoly_realCoeff]
  have hgC : Function.Injective gC := by
    apply (injective_iff_map_eq_zero gC.toRingHom).mpr
    intro p hp
    change gC p = 0 at hp
    have hp' : gC (conjugatePoly p) = 0 :=
      (DFunLike.congr_fun comm_conj p).symm.trans (by
        change conjQ (gC p) = 0
        rw [hp, map_zero])
    obtain ⟨a,b,he,ha,hb⟩ := real_polynomial_parts p
    have hpart (u : MvPolynomial (Fin d) ℝ) {c : ℂ} (hc : c ≠ 0)
        (hz : gC (C c * realCoeff u) = 0) : u = 0 := by
      rw [map_mul,comm_eval] at hz
      have hne : gC (C c) ≠ 0 := by
        rw [← algebraMap_eq,gC.commutes]
        intro hc0
        exact hc (FaithfulSMul.algebraMap_injective ℂ AC (hc0.trans (map_zero _).symm))
      have h0 := (mul_eq_zero.mp hz).resolve_left hne
      have hh : lift (gR u) = lift (gR 0) := by simpa only [map_zero] using h0
      exact hgR (hLiftInj hh)
    have ea : a = 0 := hpart a (c := 2) (by norm_num) (by rw [ha,map_add,hp,hp',add_zero])
    have eb : b = 0 := hpart b (c := 2 * Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (by rw [hb,map_sub,hp,hp',sub_zero])
    rw [he,ea,eb,map_zero,mul_zero,add_zero]
  refine ⟨d,gC,r,hgC,?_,fun j => (hC j).symm⟩
  let BR := MvPolynomial (Fin d) ℝ
  let BC := MvPolynomial (Fin d) ℂ
  let : Algebra BR AR := gR.toRingHom.toAlgebra
  let : Algebra BC AC := gC.toRingHom.toAlgebra
  have hX (i : I) : IsIntegral BC (qC (X i)) := by
    have hi : IsIntegral BR (qR (X i)) := hIR _
    have he := IsIntegral.map_of_comp_eq realCoeff lift comm hi
    simpa only [hlift, realCoeff, map_X] using he
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P y
  change IsIntegral BC (qC p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : IsIntegral BC (algebraMap BC AC (C c)) := isIntegral_algebraMap
    change IsIntegral BC (gC (C c)) at h
    simpa [gC] using h
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | mul_X a i h => rw [map_mul]; exact h.mul (hX i)

end Holant.Interpolation
