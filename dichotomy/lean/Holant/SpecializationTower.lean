import Holant.SpecializationFraction
import Holant.SpecializationPoly
import Holant.SpecializationRoots

/-! Simultaneous algebraic approximation for every element of a finitely
generated real field, with eventual exactness for each fixed equation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Polynomial IntermediateField Filter
open scoped IntermediateField Topology

variable {K : Type} [Field K] [CharZero K] [Algebra K ℝ]

omit [CharZero K] in
theorem lift_root (φ : K →+* Seq) (c : ∀ t, Approx (algebraMap K ℝ t) (φ t))
    (p : K[X]) (x : ℝ) (hp : aeval x p = 0) (hd : aeval x p.derivative ≠ 0) :
    ∃ u, Approx x u ∧ p.eval₂ φ u = 0 := by
  obtain ⟨q,hq,gq⟩ := approximate_poly φ c p
  let a := algebraMap K ℝ
  have ht (y) : Tendsto (fun n => ((q n).map embed).eval y) atTop (𝓝 ((p.map a).eval y)) := by
    rw [eval_map]
    exact hq y
  have hz : (p.map a).eval x = 0 := by rw [eval_map]; exact hp
  have he : (p.map a).derivative.eval x ≠ 0 := by rw [derivative_map,eval_map]; exact hd
  obtain ⟨u,hu,hv⟩ := select_roots (nearby hz he ht) (fun n => root_algebraic (q n))
  refine ⟨seq u,hu,?_⟩
  rw [← gq]
  exact Germ.coe_eq.mpr hv

theorem extend (φ : K →+* Seq) (c : ∀ t, Approx (algebraMap K ℝ t) (φ t)) (x : ℝ) :
    ∃ u : Seq, Nonempty (Extension K x u) := by
  by_cases h : IsIntegral K x
  · have hd := (minpoly.irreducible h).separable.aeval_derivative_ne_zero (minpoly.aeval K x)
    obtain ⟨u,hu,he⟩ := lift_root φ c (minpoly K x) x (minpoly.aeval K x) hd
    refine ⟨u,⟨φ,c,hu,?_⟩⟩
    intro p hp
    obtain ⟨q,rfl⟩ := minpoly.dvd K x hp
    rw [eval₂_mul,he,zero_mul]
  · obtain ⟨u,hu⟩ := rational_approximation x
    refine ⟨u,⟨φ,c,hu,?_⟩⟩
    intro p hp
    have eh : p = 0 := by
      by_contra he
      exact h (IsAlgebraic.isIntegral (show IsAlgebraic K x from ⟨p,he,hp⟩))
    rw [eh,eval₂_zero]

def Model (F : IntermediateField ℚ ℝ) :=
  ∃ φ : F →+* Seq, ∀ c : F, Approx (c:ℝ) (φ c)

theorem model_base : Model ⊥ := by
  let φ := (seq.comp (Pi.constRingHom ℕ ℝ)).comp (algebraMap (⊥ : IntermediateField ℚ ℝ) ℝ)
  refine ⟨φ,fun a => Approx.constant ?_⟩
  obtain ⟨q,hq⟩ := (IntermediateField.mem_bot (F := ℚ)).mp a.property
  rw [← hq]
  exact isAlgebraic_algebraMap q

theorem model (S : Finset ℝ) : Model (adjoin ℚ (S : Set ℝ)) := by
  apply induction_on_adjoin_finset S Model model_base
  rintro F x _ ⟨φ,c⟩
  obtain ⟨u,⟨E⟩⟩ := extend (K := F) φ c x
  exact ⟨E.hom,E.hom_approx⟩

end Holant.Specialization
