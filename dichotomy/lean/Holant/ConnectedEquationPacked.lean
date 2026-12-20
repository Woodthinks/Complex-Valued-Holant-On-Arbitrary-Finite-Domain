import Holant.ConnectedEquationCriterion
import Holant.RationalSeparation

/-! Ordinary blocks are polynomial in the original packed entries and
commute with field automorphisms. The four-port passing locus is closed
and invariant, so its preimages admit finite integer equations. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Interpolation

variable {I D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

private theorem block_regular (T : (I → ℂ) → Op (Fin n) D)
    (hT : ∀ a b, Regular (fun x => T x a b))
    {W : Type} [Fintype W] {E B : Bundle (Fin n)}
    (J : Block (root (Fin n)) B E W Bool) (u v : State B D) :
    Regular (fun x => J.value (padded (T x)) u v) := by
  simp only [Block.value,Matrix.of_apply]
  apply Regular.sum
  intro z
  apply Regular.prod
  intro w
  cases J.label w
  · exact Regular.const _
  · exact hT _ _

variable [Nonempty D]

theorem DoubledTests.map {T : Op (Fin n) D} (h : DoubledTests T) (σ : ℂ ≃+* ℂ) :
    DoubledTests (T.map σ) := by
  have eq (b : Bool) : padded (T.map σ) b = (padded T b).map σ := by
    cases b
    · change _ = (1 : Gate (root (Fin n)) D).map σ
      rw [Matrix.map_one _ (map_zero σ) (map_one σ)]
      rfl
    · rfl
  intro i W hW E J
  have ev : J.value (padded (T.map σ)) = (J.value (padded T)).map σ := by
    ext
    simp only [Block.value,Matrix.of_apply,Matrix.map_apply,map_sum,map_prod,eq]
  rw [ev]
  exact (Directed.passesBase_map σ _).mpr (h i J)

theorem packedMatched_hull (T : (I → ℂ) → Op (Fin n) D)
    (hT : ∀ a b, Regular (fun x => T x a b)) :
    hull {x | PackedMatched (T x)} = {x | PackedMatched (T x)} := by
  refine Set.Subset.antisymm ?_ (subset_hull _)
  intro x hx
  apply (packedMatched_iff_doubled _).mpr
  intro i W hW E J
  let f := fun y => orderedFour (spotPairSlots D i) (J.value (padded (T y)))
  have hf : f x ∈ hull {U : Four D | Directed.PassesBase U} := by
    apply hull_substitution (f := f) (fun _ => block_regular T hT J _ _) _ hx
    exact fun y hy => subset_hull _ ((packedMatched_iff_doubled (T y)).mp hy i J)
  rw [Directed.passes_hull] at hf
  exact hf

theorem packed_integer_equations [Finite I] (T : (I → ℂ) → Op (Fin n) D)
    (hT : ∀ a b, Regular (fun x => T x a b))
    (hσ : ∀ (σ : ℂ ≃+* ℂ) x, T (σ ∘ x) = (T x).map σ) :
    ∃ L : Finset (MvPolynomial I ℤ), ∀ x, PackedMatched (T x) ↔
      ∀ p ∈ L, MvPolynomial.eval₂ (algebraMap ℤ ℂ) x p = 0 := by
  apply finite_integer_equations (packedMatched_hull T hT)
  intro σ x hx
  change PackedMatched (T (σ ∘ x))
  rw [hσ,packedMatched_iff_doubled]
  exact ((packedMatched_iff_doubled (T x)).mp hx).map σ

end Holant.Many
