import Holant.BinaryRowTransfer
import Holant.WordMatrix
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Rename

/-! Projective classes and the one-wire affine cone. The generating
matrices are genuine invertible ordinary transfers times nonzero scalars.
The scalar zero enters through the polynomial equations. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Structure
open Matrix Interpolation

variable {D : Type}

/-- The nonzero scalar orbit of a transfer. -/
def scalarOrbit (M : Matrix D D ℂ) : Set (Matrix D D ℂ) :=
  {N | ∃ c : ℂ, c ≠ 0 ∧ c • M = N}

theorem scalarOrbit_eq_iff {M N : Matrix D D ℂ} :
    scalarOrbit M = scalarOrbit N ↔ ∃ c : ℂ, c ≠ 0 ∧ c • M = N := by
  constructor
  · intro e
    have h : N ∈ scalarOrbit N := ⟨1, one_ne_zero, one_smul ℂ N⟩
    rw [← e] at h
    exact h
  · rintro ⟨c, hc, rfl⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨a * c⁻¹, mul_ne_zero ha (inv_ne_zero hc), ?_⟩
      rw [mul_smul, inv_smul_smul₀ hc]
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a * c, mul_ne_zero ha hc, mul_smul _ _ _⟩

variable [Fintype D] [DecidableEq D] {F : Alphabet D}

/-- Only invertible ordinary transfers are counted projectively. -/
def ordinaryClasses (F : Alphabet D) : Set (Set (Matrix D D ℂ)) :=
  scalarOrbit '' invertibleOrdinary F

def ordinaryCone (F : Alphabet D) : Set (Matrix D D ℂ) :=
  {M | tab M ∈ hull (tab '' (⋃₀ ordinaryClasses F))}

theorem mem_ordinaryCone_iff {M : Matrix D D ℂ} :
    M ∈ ordinaryCone F ↔ ∀ P : MvPolynomial (D × D) ℂ,
      (∀ N ∈ invertibleOrdinary F, ∀ a : ℂ, a ≠ 0 → MvPolynomial.eval (a • tab N) P = 0) →
        MvPolynomial.eval (tab M) P = 0 := by
  constructor
  · intro h P hp
    apply h
    rintro _ ⟨_, ⟨_, ⟨N, hN, rfl⟩, ⟨a, ha, rfl⟩⟩, rfl⟩
    exact hp N hN a ha
  · intro h P hp
    apply h P
    intro N hN a ha
    exact hp _ ⟨a • N, ⟨scalarOrbit N, ⟨N, hN, rfl⟩, ⟨a, ha, rfl⟩⟩, rfl⟩

/-- A polynomial vanishing along a punctured line vanishes on the whole line. -/
private theorem full_line {I : Type} {P : MvPolynomial I ℂ} {v : I → ℂ}
    (h : ∀ a : ℂ, a ≠ 0 → MvPolynomial.eval (a • v) P = 0) (a : ℂ) :
    MvPolynomial.eval (a • v) P = 0 := by
  have hl : line v P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro t ht
    change (line v P).eval t = 0
    rw [eval_line]
    exact h t ht
  rw [← eval_line, hl, Polynomial.eval_zero]

theorem ordinaryCone_iff {M : Matrix D D ℂ} :
    M ∈ ordinaryCone F ↔ tab M ∈ cone (tab '' invertibleOrdinary F) := by
  rw [mem_ordinaryCone_iff]
  constructor
  · intro h P hp
    exact h P fun N hN a _ => hp _ ⟨a, _, ⟨N, hN, rfl⟩, rfl⟩
  · intro h P hp
    apply h
    rintro _ ⟨a, _, ⟨N, hN, rfl⟩, rfl⟩
    exact full_line (hp N hN) a

theorem invertibleOrdinary_subset_cone (F : Alphabet D) :
    invertibleOrdinary F ⊆ ordinaryCone F :=
  fun M hM => ordinaryCone_iff.mpr (subset_cone _ ⟨M, hM, rfl⟩)

theorem ordinaryCone_smul {M : Matrix D D ℂ} (hM : M ∈ ordinaryCone F) (a : ℂ) :
    a • M ∈ ordinaryCone F :=
  ordinaryCone_iff.mpr (cone_smul (ordinaryCone_iff.mp hM) a)

theorem zero_mem_ordinaryCone (F : Alphabet D) : (0 : Matrix D D ℂ) ∈ ordinaryCone F := by
  have h := invertibleOrdinary_subset_cone F (one_mem_invertibleOrdinary F)
  simpa only [zero_smul] using ordinaryCone_smul h 0

theorem ordinaryCone_transpose {M : Matrix D D ℂ} (h : M ∈ ordinaryCone F) :
    Mᵀ ∈ ordinaryCone F := by
  rw [mem_ordinaryCone_iff] at h ⊢
  intro P hp
  have hs := h (MvPolynomial.rename Prod.swap P) (by
    intro N hN a ha
    rw [MvPolynomial.eval_rename]
    exact hp Nᵀ (invertibleOrdinary_transpose hN) a ha)
  rw [MvPolynomial.eval_rename] at hs
  exact hs

theorem outside_ordinaryCone {M : Matrix D D ℂ} (h : M ∈ ordinary F)
    (ho : M ∉ ordinaryCone F) : M ≠ 0 ∧ M.det = 0 := by
  constructor
  · intro hz
    exact ho (hz.symm ▸ zero_mem_ordinaryCone F)
  · by_contra hn
    exact ho (invertibleOrdinary_subset_cone F ⟨h, hn⟩)

theorem ordinaryCone_finite_equations (F : Alphabet D) :
    ∃ s : Finset (MvPolynomial (D × D) ℂ), ∀ M : Matrix D D ℂ,
      M ∈ ordinaryCone F ↔ ∀ P ∈ s, MvPolynomial.eval (tab M) P = 0 := by
  obtain ⟨s, hs⟩ := finite_equations (tab '' (⋃₀ ordinaryClasses F))
  exact ⟨s, fun M => hs (tab M)⟩

end Holant.Structure
