import Framework.Basis
import Framework.Twin

/-! The dimension test for a prescribed list of binary directions.
It uses only the dual basis, so the index group need not be abelian. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.CapBasis
open Matrix Module
open scoped Kronecker ComplexConjugate
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
variable (B : CapBasis ℂ D I)

def tester (i j : I) := (B.dual i)ᵀ ⊗ₖ ((B.dual j)ᵀ.map conj)

theorem mixed (M : Matrix D D ℂ) (i j : I) :
    trace (B.tester i j * sharp M) = B.coeff M i * conj (B.coeff M j) := by
  rw [tester,sharp,← Matrix.mul_kronecker_mul,← Matrix.map_mul,trace_kronecker,
    ← AddMonoidHom.map_trace]
  rfl

abbrev diagonalSpace := Submodule.span ℂ (Set.range (sharp ∘ B.L))

theorem diagonal_eval (c : I → ℂ) (i j : I) :
    trace (B.tester i j * ∑ k, c k • sharp (B.L k)) = if i=j then c i else 0 := by
  rw [Matrix.mul_sum,trace_sum]
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,B.mixed,coeff,B.delta]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases he : i=j <;> simp [he]
  · intro k _ hk
    simp [hk]

theorem sharp_independent : LinearIndependent ℂ (sharp ∘ B.L) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have e := B.diagonal_eval c i i
  simp only [Function.comp_apply] at h
  simpa [h] using e.symm

theorem diagonal_dimension : finrank ℂ B.diagonalSpace = Fintype.card D ^ 2 :=
  (finrank_span_eq_card B.sharp_independent).trans B.card

variable [Nonempty I]

theorem sharp_membership (M : Matrix D D ℂ) :
    sharp M ∈ B.diagonalSpace ↔ ∃ (i : I) (z : ℂ), M = z • B.L i := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    apply (B.on_line M).mpr
    intro i j hi hj
    by_contra ne
    have e := B.diagonal_eval c i j
    simp only [Function.comp_apply] at hc
    rw [hc,B.mixed,ite_eq_right ne] at e
    exact mul_ne_zero hi (by simpa using hj : conj (B.coeff M j) ≠ 0) e
  · rintro ⟨i,z,rfl⟩
    rw [sharp_scale]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable {C : Type} (X : C → Matrix D D ℂ)

def Supplied : Prop := ∀ i, ∃ (a : C) (z : ℂ), z ≠ 0 ∧ X a = z • B.L i

abbrev doubled (X : C → Matrix D D ℂ) :=
  Submodule.span ℂ (Set.range (sharp ∘ X))

omit [Nonempty I] in
theorem supplied_le (h : B.Supplied X) : B.diagonalSpace ≤ doubled X := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,z,hz,eq⟩ := h i
  have g : sharp (X a) ∈ doubled X := Submodule.subset_span (Set.mem_range_self a)
  rw [eq,sharp_scale] at g
  exact ((doubled X).smul_mem_iff (mul_ne_zero hz (by simpa using hz : conj z ≠ 0))).mp g

/-- The first two conditions of the regular test, on the actual binary
family X. The dimension detects an additional direction, even a singular one. -/
theorem regular_test (h : B.Supplied X) :
    (∀ a, ∃ (i : I) (z : ℂ), X a = z • B.L i) ↔
      finrank ℂ (doubled X) = Fintype.card D ^ 2 := by
  have le := B.supplied_le X h
  constructor
  · intro dir
    have g : doubled X ≤ B.diagonalSpace := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact (B.sharp_membership _).mpr (dir a)
    rw [le_antisymm g le, B.diagonal_dimension]
  · intro dim a
    have eq := Submodule.eq_of_le_of_finrank_eq le (B.diagonal_dimension.trans dim.symm)
    apply (B.sharp_membership _).mp
    rw [eq]
    exact Submodule.subset_span (Set.mem_range_self a)

end Holant.Framework.CapBasis
