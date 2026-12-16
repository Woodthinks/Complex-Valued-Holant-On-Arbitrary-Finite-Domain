import Holant.Specialization
import Mathlib.Topology.Sequences

/-! Approximation of one polynomial with coefficients from an embedded
field. The same representing sequences work at each fixed real point and
at a moving argument. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Polynomial Filter
open scoped Topology

abbrev RA := algebraicClosure ℚ ℝ

def embed := algebraMap RA ℝ

theorem root_algebraic (p : RA[X]) (y : ℝ) (hy : y ∈ (p.map embed).roots) :
    IsAlgebraic ℚ y := by
  have hz : p ≠ 0 := by intro e; simp [e] at hy
  have h : IsAlgebraic RA y := ⟨p,hz,by
    rw [aeval_def,eval₂_eq_eval_map]
    exact isRoot_of_mem_roots hy⟩
  by_contra ht
  exact (Transcendental.algebraicClosure (show Transcendental ℚ y from ht)) h

theorem approximate_poly {K : Type} [Field K] [Algebra K ℝ]
    (φ : K →+* Seq) (c : ∀ a, Approx (algebraMap K ℝ a) (φ a)) (p : K[X]) :
    ∃ q : ℕ → RA[X],
      (∀ y : ℝ, Tendsto (fun n => ((q n).map embed).eval y) atTop (𝓝 (aeval y p))) ∧
      (∀ y : ℕ → ℝ, seq (fun n => ((q n).map embed).eval (y n)) = p.eval₂ φ (seq y)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q,hq,gq⟩ := hp
    obtain ⟨s,hs,gs⟩ := hr
    refine ⟨fun n => q n + s n,fun y => ?_,fun y => ?_⟩
    · simpa only [Polynomial.map_add,eval_add,map_add] using (hq y).add (hs y)
    · simp only [Polynomial.map_add,eval_add,eval₂_add,← gq,← gs]
      exact map_add seq (fun n => ((q n).map embed).eval (y n)) (fun n => ((s n).map embed).eval (y n))
  | monomial i b =>
    obtain ⟨f,hf,ft,fa⟩ := c b
    let g (n : ℕ) : RA := ⟨f n,mem_algebraicClosure_iff.mpr (fa n)⟩
    have e (n : ℕ) : embed (g n) = f n := rfl
    refine ⟨fun n => monomial i (g n),fun y => ?_,fun y => ?_⟩
    · simp only [eval_map,eval₂_monomial,aeval_def,e]
      exact ft.mul tendsto_const_nhds
    · simp only [eval_map,eval₂_monomial,e,← hf]
      change seq (f * y^i) = _
      rw [map_mul,map_pow]

theorem rational_approximation (x : ℝ) : ∃ u, Approx x u := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (𝕜 := ℝ) x)
  refine ⟨seq f, f,rfl,ht,?_⟩
  intro n
  obtain ⟨q,hq⟩ := hf n
  rw [← hq]
  exact isAlgebraic_algebraMap q

end Holant.Specialization
