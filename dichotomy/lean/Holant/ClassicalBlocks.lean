import Holant.ClassicalIncidence
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The summands of a matched state

A full left marginal yields a complete family of pairwise annihilating
projections. Membership in the support of the density can be checked in the
span of its Kraus columns, including singular densities.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix
open scoped MatrixOrder ComplexOrder

variable {U Y I : Type} [Fintype U] [Fintype Y] [Fintype I]

theorem amplitude_nonempty (p : Amplitudes I) : Nonempty I := by
  by_contra he
  have hem : IsEmpty I := not_nonempty_iff.mp he
  have h := p.total
  simp at h

theorem gram_image (A : Matrix U I ℂ) :
    LinearMap.range (A*Aᴴ).mulVecLin = LinearMap.range A.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (Matrix.rank_self_mul_conjTranspose A)
  rw [Matrix.mulVecLin_mul]
  rintro _ ⟨v,rfl⟩
  exact ⟨Aᴴ.mulVecLin v,rfl⟩

/-- The support is the range of the positive operator on the two bundles. -/
def Contains (R : Op (U × Y)) (v : U → ℂ) (w : Y → ℂ) :=
  (fun p => v p.1 * w p.2) ∈ LinearMap.range R.mulVecLin

theorem contains_iff (K : I → Matrix U Y ℂ) (v : U → ℂ) (w : Y → ℂ) :
    Contains (choi K) v w ↔
      ∃ z : I → ℂ, ∀ x y, (∑ i, K i x y * z i) = v x * w y := by
  let A := Matrix.of fun (p : U × Y) i => K i p.1 p.2
  have he : choi K = A * Aᴴ := by
    ext p q
    simp only [choi,A,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Contains,he,gram_image]
  exact ⟨fun ⟨z,hz⟩ => ⟨z,fun x y => congrFun hz (x,y)⟩,
    fun ⟨z,hz⟩ => ⟨z,funext fun p => hz _ _⟩⟩

namespace MatchedSpace

variable (M : Blocks U Y)

def block (i : Fin M.n) : Op U := M.L.diagonal (fun t => if t.1 = i then 1 else 0)

theorem block_mul (i j : Fin M.n) :
    block M i * block M j = if i = j then block M i else 0 := by
  rw [block,block,Frame.diagonal_product]
  split
  next he =>
    subst j
    apply congrArg M.L.diagonal
    funext t
    split <;> simp
  next he =>
    have hz (t : M.AB) : (if t.1 = i then (1:ℂ) else 0) * (if t.1 = j then 1 else 0) = 0 := by
      by_cases hx : t.1 = i
      · simp [hx,he]
      · simp [hx]
    simp only [hz,Frame.diagonal,zero_smul,Finset.sum_const_zero]

theorem block_diag (i : Fin M.n) : block M i * block M i = block M i := by
  simp only [block_mul,↓reduceIte]

theorem block_unit (t : M.AB) : block M t.1 * M.L.unit t t = M.L.unit t t := by
  simp only [block,Frame.diagonal_mul,↓reduceIte,one_smul]

theorem block_live (i : Fin M.n) : block M i ≠ 0 := by
  obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
  obtain ⟨b⟩ := amplitude_nonempty (M.beta i)
  intro h
  have ht := congrArg trace (block_unit M ⟨i,a,b⟩)
  simp only [h,Matrix.zero_mul,Matrix.trace_zero,M.L.unit_trace,↓reduceIte,zero_ne_one] at ht

theorem block_sum [DecidableEq U] (h : (left M.rho).PosDef) :
    (∑ i, block M i) = 1 := by
  apply h.isUnit.mul_left_inj.mp
  rw [Matrix.one_mul,M.left_rho,Matrix.sum_mul]
  simp only [block,Frame.diagonal_product]
  unfold Frame.diagonal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul,ite_smul]

theorem block_single {i : Fin M.n} (s : M.AB) (hs : s.1 = i)
    (hone : ∀ t : M.AB, t.1 = i → t = s) :
    block M i = M.L.unit s s := by
  unfold block Frame.diagonal
  rw [Finset.sum_eq_single s]
  · simp only [hs,↓reduceIte,one_smul]
  · intro t _ ht
    simp only [mt (hone t) ht,↓reduceIte,zero_smul]
  · exact fun ha => (ha (Finset.mem_univ _)).elim

end MatchedSpace

end Holant.Pauli

