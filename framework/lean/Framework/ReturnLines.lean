import Framework.Spectral
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Spectral information from diagonal returns in a basis of invariant lines. A line may be killed or sent to another line. No diagonalizability is required. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Returns
open Matrix

structure Coordinates (J I : Type) [Fintype I] [DecidableEq I] where
  V : I → J → ℂ
  read : (J → ℂ) → I → ℂ
  rule : ∀ c i j, read (c • V i) j=if i=j then c else 0
  expand : ∀ x, ∑ i, read x i • V i=x

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
namespace Coordinates

variable (B : Coordinates J I)

def monomial (A : Matrix J J ℂ) := ∀ i, ∃ (j : I) (c : ℂ), A *ᵥ B.V i=c • B.V j

def ret (A : Matrix J J ℂ) (i : I) := B.read (A *ᵥ B.V i) i

omit [Fintype J] in
theorem nonzero (i : I) : B.V i ≠ 0 := by
  intro h
  have e := B.rule 1 i i
  have z := B.rule 0 i i
  rw [h,one_smul,ite_eq_left rfl] at e
  rw [zero_smul,ite_eq_left rfl] at z
  exact one_ne_zero (e.symm.trans z)

variable [DecidableEq J]

theorem root {A : Matrix J J ℂ} (h : B.monomial A) {i : I} (p : B.ret A i ≠ 0) :
    B.ret A i ∈ A.charpoly.roots := by
  obtain ⟨j,c,e⟩ := h i
  have t : B.ret A i=if j=i then c else 0 := by rw [ret,e,B.rule]
  have s : j=i := by by_contra u; exact p (t.trans (ite_eq_right u))
  subst j
  rw [ite_eq_left rfl] at t
  rw [Polynomial.mem_roots (charpoly_monic _).ne_zero,← charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := B.V i)
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [toLin'_apply,t,e]),B.nonzero i⟩

theorem visible (z : J → ℂ) (hn : z ≠ 0) : ∃ i, z ⬝ᵥ B.V i ≠ 0 := by
  by_contra! h
  apply hn
  ext j
  rw [← dotProduct_single_one z j,← B.expand (Pi.single j 1),dotProduct_sum]
  simp [dotProduct_smul,h]

theorem left {A : Matrix J J ℂ} {x : ℂ} (h : x ∈ A.charpoly.roots) :
    ∃ z : J → ℂ, z ≠ 0 ∧ ∀ (n : ℕ) (w : J → ℂ), z ⬝ᵥ (A^n *ᵥ w)=x^n*(z ⬝ᵥ w) := by
  rw [Polynomial.mem_roots (charpoly_monic _).ne_zero,← charpoly_transpose,← charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨z,hz⟩ := h.exists_hasEigenvector
  have p := hz.apply_eq_smul
  rw [toLin'_apply,mulVec_transpose] at p
  refine ⟨z,hz.2,fun n w => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,dotProduct_mulVec,p,smul_dotProduct,
      smul_eq_mul,ih,pow_succ',mul_assoc]

theorem follow {A : Matrix J J ℂ} (h : B.monomial A) (i : I) (n : ℕ) :
    ∃ (j : I) (c : ℂ), A^n *ᵥ B.V i=c • B.V j := by
  induction n with
  | zero => exact ⟨i,1,by simp⟩
  | succ n ih =>
    obtain ⟨j,c,e⟩ := ih
    obtain ⟨k,b,d⟩ := h j
    exact ⟨k,c*b,by rw [pow_succ',← mulVec_mulVec,e,mulVec_smul,d,smul_smul]⟩

end Coordinates

end Holant.Framework.Returns
