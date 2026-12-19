import Holant.ZariskiGeneric
import Mathlib.Algebra.MvPolynomial.Funext

/-! A nonempty open set of real base points with lifts is enough to
obtain a generic lift when polynomial relations can be excluded on
the base. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Set

variable {I J L K : Type}

theorem dense_nonzero_polynomial_on_real_points {P : MvPolynomial J ℂ} (hP : P ≠ 0) :
    Dense {y : J → ℝ | MvPolynomial.eval (Complex.ofReal ∘ y) P ≠ 0} := by
  have h : ∃ y : J → ℝ, MvPolynomial.eval (Complex.ofReal ∘ y) P ≠ 0 := by
    by_contra! hn
    apply hP
    apply MvPolynomial.funext_set (fun _ => range Complex.ofReal)
      (fun _ => infinite_range_of_injective Complex.ofReal_injective)
    intro y hy
    choose v hv using fun j => hy j (mem_univ j)
    have he : Complex.ofReal ∘ v = y := funext hv
    rw [← he, hn, map_zero]
  obtain ⟨b, hb⟩ := h
  intro a
  let c (t : ℝ) : J → ℝ := a + t • (b - a)
  let C (t : ℂ) : J → ℂ :=
    (Complex.ofReal ∘ a) + t • ((Complex.ofReal ∘ b) - (Complex.ofReal ∘ a))
  obtain ⟨q, hq⟩ := (PolynomialCurve.segment (Complex.ofReal ∘ a) (Complex.ofReal ∘ b)).eval P
  have he (t : ℝ) : q.eval (t : ℂ) = MvPolynomial.eval (Complex.ofReal ∘ c t) P := by
    apply (hq _).trans
    apply congrArg (fun y => MvPolynomial.eval y P)
    change C (t : ℂ) = Complex.ofReal ∘ c t
    funext j
    simp [C, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq0 : q ≠ 0 := by
    intro e
    have hzero := he 1
    rw [e, Polynomial.eval_zero] at hzero
    exact hb (by simpa [c] using hzero.symm)
  have hfinite := (Polynomial.finite_setOfPred_isRoot hq0).preimage
    (show InjOn Complex.ofReal _ from Complex.ofReal_injective.injOn)
  have hd := (dense_univ.sdiff_finite hfinite) 0
  have hc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hcl : a ∈ closure (c '' (univ \ Complex.ofReal ⁻¹' {z | q.IsRoot z})) := by
    simpa only [c, zero_smul, add_zero] using mem_closure_image hc.continuousAt hd
  apply closure_mono _ hcl
  rintro _ ⟨t, ht, rfl⟩
  exact fun hz => ht.2 (show q.eval (t : ℂ) = 0 from (he t).trans hz)

theorem exists_generic_of_open_real_base_lifts [Fintype J] [Countable L] [CommRing K]
    [Countable K] (φ : K →+* ℂ) {R S : Set (I → ℂ)} (hRS : R ⊆ S)
    (f : (I → ℂ) → J → ℂ) (g : (I → ℂ) → L → ℂ)
    {U : Set (J → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hlift : ∀ y ∈ U, ∃ w ∈ R, f w = Complex.ofReal ∘ y)
    (havoid : ∀ P : MvPolynomial L K, (∃ w ∈ S, MvPolynomial.eval₂ φ (g w) P ≠ 0) →
      ∃ Q : MvPolynomial J ℂ, Q ≠ 0 ∧ ∀ w ∈ S, MvPolynomial.eval₂ φ (g w) P = 0 →
        MvPolynomial.eval (f w) Q = 0) :
    ∃ w ∈ R, GenericOver φ (g '' S) (g w) := by
  let tests := {P : MvPolynomial L K // ∃ w ∈ S, MvPolynomial.eval₂ φ (g w) P ≠ 0}
  let : Countable (MvPolynomial L K) :=
    Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  let : BaireSpace U := hU.baireSpace
  let : Nonempty U := hne.to_subtype
  choose Q hQ htest using fun p : tests => havoid p.val p.property
  let V (p : tests) : Set U := {y | MvPolynomial.eval (Complex.ofReal ∘ y.val) (Q p) ≠ 0}
  have hV (p : tests) : IsOpen (V p) := by
    apply isOpen_ne_fun _ continuous_const
    exact (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun j => Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_subtype_val))
  have hd (p : tests) : Dense (V p) := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    have ho := hU.isOpenMap_subtype_val W hW
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ :=
      (dense_iff_inter_open.mp (dense_nonzero_polynomial_on_real_points (hQ p)))
        (Subtype.val '' W) ho (hWne.image Subtype.val)
    exact ⟨v, hv, hy⟩
  obtain ⟨y, hy⟩ := (dense_iInter_of_isOpen hV hd).nonempty
  obtain ⟨w, hw, hfw⟩ := hlift y y.property
  refine ⟨w, hw, fun P => ?_⟩
  constructor
  · intro hP _ hy'
    obtain ⟨v, hv, rfl⟩ := hy'
    by_contra hz
    let p : tests := ⟨P, v, hv, hz⟩
    have hz' := htest p w (hRS hw) hP
    rw [hfw] at hz'
    exact (mem_iInter.mp hy p) hz'
  · intro h
    exact h (g w) ⟨w, hRS hw, rfl⟩

end Holant.Interpolation
