import Holant.ClassicalDisplay
import Holant.SharedJoint
import Holant.ClassicalComplete

/-! A simultaneous scalar frame on the occupied space, with the unused
complement removed before taking a logarithm or a valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Pauli.Display
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation
open scoped MatrixOrder ComplexOrder Classical
variable {X K I : Type} [Fintype X] [Fintype K] [DecidableEq K] [Fintype I]
    {U : Matrix X K ℂ} {E : I → Op X}

omit [DecidableEq K] in
theorem in_range (h : Sectors E) (hs : ∑ i, E i = U * Uᴴ) (i : I) :
    expand U (expand Uᴴ (E i)) = E i := by
  rw [expand_comp,expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ← hs,h.sum_fix,h.fix_sum]

omit [DecidableEq K] in
theorem on_range (h : Sectors E) (hs : ∑ i, E i = U * Uᴴ) (f : I → ℂ) :
    expand U (expand Uᴴ (diag E f)) = diag E f := by
  simp only [diag,expand_sum,expand_scalar,in_range h hs]

omit [Fintype X] in
private theorem diag_sum (V : Rot K) (f : I → K → ℂ) :
    rotateDiagonal V (∑ i, f i) = ∑ i, rotateDiagonal V (f i) := by
  unfold rotateDiagonal
  rw [← map_sum]
  congr 1
  ext a b
  by_cases e : a = b
  · subst b
    simp [Matrix.sum_apply]
  simp [Matrix.sum_apply,Matrix.diagonal_apply_ne _ e]

theorem frame (h : Sectors E) (hu : Uᴴ * U = 1) (hs : ∑ i, E i = U * Uᴴ) :
    ∃ (V : Rot K) (l : K → I), ∀ f : I → ℂ,
      expand Uᴴ (diag E f) = rotateDiagonal V (f ∘ l) := by
  let F := fun i => expand Uᴴ (E i)
  have eq : ∀ i j, F i * F j = expand Uᴴ (E i * E j) := by
    intro i j
    unfold F
    simp only [expand,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U,← Matrix.mul_assoc U,
      ← hs,h.sum_fix,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have hc : ∀ i j, Commute (F i) (F j) := by
    intro i j
    by_cases e : i = j
    · subst j; exact Commute.refl _
    change F i * F j = F j * F i
    rw [eq,eq,h.orth _ _ e,h.orth _ _ (Ne.symm e)]
  obtain ⟨V,r,hr⟩ := joint F (fun i => show (F i)ᴴ = F i by
    unfold F; rw [expand_star,h.adj]) hc
  let z := fun i k => (r i k : ℂ)
  have hv : ∀ i, rotateDiagonal V (z i) = F i := hr
  have ha : ∑ i, z i = 1 := by
    apply rotateDiagonal_injective V
    rw [diag_sum,rotateDiagonal_one]
    simp only [hv,F]
    rw [← expand_sum,hs,expand,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,hu,Matrix.one_mul,hu]
  have hl : ∀ k, ∃ i, z i k ≠ 0 := by
    intro k
    by_contra! hn
    have b := congrFun ha k
    simp [hn] at b
  choose l hl using hl
  refine ⟨V,l,fun f => ?_⟩
  have hf : expand Uᴴ (diag E f) = rotateDiagonal V (∑ i,f i • z i) := by
    rw [diag_sum]
    simp only [diag,expand_sum,expand_scalar,rotateDiagonal_smul,hv,F]
  rw [hf]
  congr 1
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (l k) (mem_univ _)]
  · have hi : z (l k) * z (l k) = z (l k) := by
      apply rotateDiagonal_injective V
      rw [← rotateDiagonal_mul,hv,eq,h.idem]
    have ho := mul_right_cancel₀ (hl k) ((congrFun hi k).trans (one_mul _).symm :
      z (l k) k * z (l k) k = 1 * z (l k) k)
    simp [ho]
  intro i _ hne
  have hi : z i * z (l k) = 0 := by
    apply rotateDiagonal_injective V
    rw [← rotateDiagonal_mul,hv,hv,eq,h.orth _ _ hne,rotateDiagonal_zero,
      expand,Matrix.mul_zero,Matrix.zero_mul]
  have ho := (mul_eq_zero.mp (show z i k * z (l k) k = 0 from congrFun hi k)).resolve_right (hl k)
  simp [ho]

end Holant.Pauli.Display
