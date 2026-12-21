import Holant.Resonance
import Holant.Regular
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A polynomial nonresonance test which works uniformly in the sampling
period. The finite exceptional ratios are bounded by the number field and
the dimension of the representation at the chosen degree. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation.Orbit

open Matrix Module
variable {J I : Type} [Fintype J] [DecidableEq J]

def detect (z : ℂ) (A : Matrix J J ℂ) : Matrix (J × J) (J × J) ℂ :=
  Matrix.of fun x y =>
    (if x.2 = y.2 then A x.1 y.1 else 0) - z * (if x.1 = y.1 then A x.2 y.2 else 0)

theorem detect_act (z : ℂ) (A : Matrix J J ℂ) (v : J × J → ℂ) (i j : J) :
    (detect z A *ᵥ v) (i,j) =
      ∑ k, A i k * v (k,j) - z * ∑ k, A j k * v (i,k) := by
  simp only [detect,mulVec,dotProduct,of_apply,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,← Finset.mul_sum,Fintype.sum_prod_type]
  simp [ite_mul,Finset.sum_ite_eq]

theorem detect_one (z : ℂ) (hz : z ≠ 1) :
    (detect z (1 : Matrix J J ℂ)).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  ext ⟨i,j⟩
  have e := congrFun he (i,j)
  rw [detect_act] at e
  simp [Matrix.one_apply,ite_mul] at e
  exact (mul_eq_zero.mp (show (1-z)*v (i,j) = 0 by rw [sub_mul,one_mul]; exact e)).resolve_left
    (sub_ne_zero.mpr (Ne.symm hz))

theorem detect_zero {A : Matrix J J ℂ} {a b : ℂ} (ha : Root A.toLin' a) (hb : Root A.toLin' b)
    (h0 : b ≠ 0) : (detect (a/b) A).det = 0 := by
  obtain ⟨u,hu,ea⟩ := ha
  obtain ⟨v,hv,eb⟩ := hb
  change A *ᵥ u = a • u at ea
  change A *ᵥ v = b • v at eb
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun x => u x.1 * v x.2,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact fun h => mul_ne_zero hi hj (congrFun h (i,j))
  · ext ⟨i,j⟩
    rw [detect_act]
    have h₁ : (∑ k, A i k * (u k * v j)) = a * u i * v j := by
      rw [← show (A *ᵥ u) i = a * u i from congrFun ea i]
      simp [mulVec,dotProduct,Finset.sum_mul,mul_assoc]
    have h₂ : (∑ k, A j k * (u i * v k)) = u i * (b * v j) := by
      rw [← show (A *ᵥ v) j = b * v j from congrFun eb j]
      simp only [mulVec,dotProduct,Finset.mul_sum,mul_left_comm (u i)]
    rw [h₁,h₂,Pi.zero_apply]
    field_simp
    ring

theorem root_charpoly {A : Matrix J J ℂ} {a : ℂ} (h : Root A.toLin' a) :
    a ∈ A.charpoly.roots := by
  obtain ⟨v,hv,he⟩ := h
  rw [Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero, ← Matrix.charpoly_toLin',
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr he,hv⟩

def bad (N : ℕ) : Finset ℂ :=
  ((Polynomial.X ^ N - 1 : Polynomial ℂ).roots.toFinset).erase 1

theorem bad_iff {z : ℂ} {N : ℕ} (hn : 0 < N) : z ∈ bad N ↔ z ≠ 1 ∧ z ^ N = 1 := by
  have h : (Polynomial.X^N - 1 : Polynomial ℂ) ≠ 0 := by
    intro he
    have e := congrArg (Polynomial.eval 0) he
    simp [hn.ne'] at e
  simp [bad,Polynomial.mem_roots h,Polynomial.IsRoot.def,sub_eq_zero]

def gate (N : ℕ) (A : Matrix J J ℂ) : ℂ :=
  ∏ z : ↥(bad N), (detect z.val A).det

theorem gate_one (N : ℕ) : gate N (1 : Matrix J J ℂ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => detect_one _ (Finset.mem_erase.mp i.property).1

theorem gate_regular (N : ℕ) {A : (I → ℂ) → Matrix J J ℂ}
    (ha : ∀ i j, Regular (fun x => A x i j)) : Regular (fun x => gate N (A x)) := by
  apply Regular.prod
  intro z
  apply Regular.det
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [detect,Matrix.of_apply]
  apply Regular.sub
  · split <;> first | exact ha _ _ | exact Regular.const _
  · apply Regular.mul (Regular.const _)
    split <;> first | exact ha _ _ | exact Regular.const _

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

theorem gate_separates (A : Matrix J J K)
    (h : gate (Orders.exponent K (Fintype.card J)) (A.map (algebraMap K ℂ)) ≠ 0)
    (hi : Function.Injective (A.map (algebraMap K ℂ)).toLin') {n : ℕ} (hn : 0 < n) :
    Separated (A.map (algebraMap K ℂ)).toLin' n := by
  intro a b ha hb he
  have hb0 : b ≠ 0 := by
    rintro rfl
    obtain ⟨w,hw,hw'⟩ := hb
    exact hw (hi (by rw [hw',zero_smul,map_zero]))
  by_contra hne
  have hp : (a / b) ^ Orders.exponent K (Fintype.card J) = 1 :=
    Orders.root_ratio_pow A (root_charpoly ha) (root_charpoly hb)
      ⟨n,hn,by rw [div_pow,he,div_self (pow_ne_zero _ hb0)]⟩
  have hm := (bad_iff (Orders.exponent_pos (K := K) (Fintype.card J))).mpr
    (show a/b ≠ 1 ∧ _ from ⟨fun h' => hne ((div_eq_one_iff_eq hb0).mp h'),hp⟩)
  exact h (Finset.prod_eq_zero (Finset.mem_univ (⟨a/b,hm⟩ : ↥(bad _))) (detect_zero ha hb hb0))

end Holant.Interpolation.Orbit
