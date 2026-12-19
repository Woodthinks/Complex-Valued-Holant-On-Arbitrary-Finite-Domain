import Holant.Regular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! Nonvanishing along polynomial curves and density in parametrized
complex algebraic sets. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Set

variable {I J : Type}

theorem Regular.continuous {g : (I → ℂ) → ℂ} (hg : Regular g) : Continuous g := by
  obtain ⟨P, hP⟩ := hg
  exact (MvPolynomial.continuous_eval P).congr hP

/-- Every coordinate of this curve is polynomial in a single parameter. -/
def PolynomialCurve (c : ℂ → I → ℂ) : Prop :=
  ∀ i, ∃ p : Polynomial ℂ, ∀ t, p.eval t = c t i

theorem PolynomialCurve.continuous {c : ℂ → I → ℂ} (hc : PolynomialCurve c) :
    Continuous c := by
  apply continuous_pi
  intro i
  obtain ⟨p, hp⟩ := hc i
  exact p.continuous.congr hp

theorem PolynomialCurve.eval {c : ℂ → I → ℂ} (hc : PolynomialCurve c)
    (P : MvPolynomial I ℂ) : ∃ p : Polynomial ℂ, ∀ t, p.eval t = MvPolynomial.eval (c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun t => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul_X P i hP =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨a, ha⟩ := hc i
    exact ⟨p * a, fun t => by simp [hp, ha]⟩

theorem PolynomialCurve.map {c : ℂ → I → ℂ} (hc : PolynomialCurve c)
    {f : (I → ℂ) → J → ℂ} (hf : ∀ j, Regular (fun x => f x j)) :
    PolynomialCurve (f ∘ c) := by
  intro j
  obtain ⟨P, hP⟩ := hf j
  obtain ⟨p, hp⟩ := hc.eval P
  exact ⟨p, fun t => (hp t).trans (hP (c t))⟩

theorem PolynomialCurve.segment (x y : I → ℂ) :
    PolynomialCurve (fun t => x + t • (y - x)) := by
  intro i
  exact ⟨Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i), fun t => by simp⟩

/-- A point on a polynomial curve can be approached along the same curve
while avoiding the zero locus of a polynomial nonzero somewhere on it. -/
theorem PolynomialCurve.mem_closure_restrict {S : Set (I → ℂ)}
    {c : ℂ → I → ℂ} (hc : PolynomialCurve c) (hS : ∀ t, c t ∈ S)
    {g : (I → ℂ) → ℂ} (hg : Regular g) {s : ℂ} (hs : g (c s) ≠ 0) (t : ℂ) :
    c t ∈ closure {x | x ∈ S ∧ g x ≠ 0} := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨p, hp⟩ := hc.eval P
  have he (u : ℂ) : p.eval u = g (c u) := (hp u).trans (hP (c u))
  have hp0 : p ≠ 0 := by
    intro e
    apply hs
    rw [← he s, e, Polynomial.eval_zero]
  have hfinite := Polynomial.finite_setOfPred_isRoot hp0
  have hd := dense_univ.sdiff_finite hfinite
  apply closure_mono _ (mem_closure_image hc.continuous.continuousAt (hd t))
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨hS u, fun h => hu.2 (show p.eval u = 0 from (he u).trans h)⟩

theorem Regular.dense_nonzero {g : (I → ℂ) → ℂ} (hg : Regular g)
    (hne : ∃ x, g x ≠ 0) : Dense {x | g x ≠ 0} := by
  obtain ⟨y, hy⟩ := hne
  intro x
  have hh := (PolynomialCurve.segment x y).mem_closure_restrict (S := univ)
    (fun _ => mem_univ _) hg (s := 1) (by simpa using hy) 0
  simpa using hh

/-- A nonempty principal open cut of a polynomial image has the same
ordinary closure as the whole image. The image need not be closed. -/
theorem closure_restrict_polynomial_image {f : (I → ℂ) → J → ℂ}
    (hf : ∀ j, Regular (fun x => f x j)) {g : (J → ℂ) → ℂ}
    (hg : Regular g) (hne : ∃ x, g (f x) ≠ 0) :
    closure {y | y ∈ range f ∧ g y ≠ 0} = closure (range f) := by
  apply (closure_mono fun _ hy => hy.1).antisymm
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x, rfl⟩
  have hc : Continuous f := continuous_pi fun i => (hf i).continuous
  have hd := (hg.comp hf).dense_nonzero hne
  apply closure_mono _ (mem_closure_image hc.continuousAt (hd x))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨mem_range_self _, hy⟩

/-- On an algebraic set parametrized by a polynomial map, every nonempty
principal open cut has equal ordinary and complex Zariski closures. -/
theorem closure_eq_hull_restrict_polynomial_image {f : (I → ℂ) → J → ℂ}
    (hf : ∀ j, Regular (fun x => f x j)) (halg : hull (range f) = range f)
    {g : (J → ℂ) → ℂ} (hg : Regular g) (hne : ∃ x, g (f x) ≠ 0) :
    closure {y | y ∈ range f ∧ g y ≠ 0} = hull {y | y ∈ range f ∧ g y ≠ 0} := by
  apply (closure_minimal (subset_hull _) (hull_closed _)).antisymm
  have hh : hull {y | y ∈ range f ∧ g y ≠ 0} ⊆ hull (range f) :=
    hull_mono fun _ h => h.1
  rw [halg] at hh
  rw [closure_restrict_polynomial_image hf hg hne]
  exact hh.trans subset_closure

end Holant.Interpolation
