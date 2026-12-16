import Holant.ChannelSectors

/-!
# Strict contrasts between joint sectors

The trace contraction of a commuting interaction has joint eigenvalues
forming a real Gram matrix. Its contrast between two sectors is the sum
of squared differences of all their coefficient entries.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable {I : Type} [Fintype I] [Fintype X] [Fintype Y]

def gramValue (z : I → Y → Y → ℂ) (i j : I) : ℂ :=
  ∑ a, ∑ b, z i a b * z j b a

def contrastMatrix (z : I → Y → Y → ℂ) : Matrix I I ℝ :=
  Matrix.of fun i j => (gramValue z i j).re

omit [Fintype I] in
theorem gramValue_symm (z : I → Y → Y → ℂ) (i j : I) :
    gramValue z i j = gramValue z j i := by
  rw [gramValue,gramValue,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [DecidableEq X] [DecidableEq Y]
variable {R : TypedReturns β} {H : Op (X × Y)} {P : I → Op X} {z : I → Y → Y → ℂ}

theorem Sectors.gram_real (s : Sectors H P z) (h : Interaction R τX τY H) (hc : Commuting H)
    (i j : I) : (contrastMatrix z i j : ℂ) = gramValue z i j := by
  have hs : star (gramValue z i j) = gramValue z i j := by
    rw [gramValue,star_sum,Finset.sum_comm]
    simp only [star_sum,star_mul,s.adjoint h hc,mul_comm]
  have hi := congrArg Complex.im hs
  change -(gramValue z i j).im = (gramValue z i j).im at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; linarith

omit [Fintype X] [DecidableEq X] in
theorem pair_sum {J : Type} [Fintype J] (f : J → Op X) (A : Op X) :
    A ⊗ₖ (∑ j, f j) = ∑ j, A ⊗ₖ f j := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.sum_apply,Finset.mul_sum]

omit [Fintype X] [DecidableEq X] in
theorem sum_pair {J : Type} [Fintype J] (f : J → Op X) (A : Op X) :
    (∑ j, f j) ⊗ₖ A = ∑ j, f j ⊗ₖ A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.sum_apply,Finset.sum_mul]

theorem Sectors.coupling_eq (s : Sectors H P z) (h : Interaction R τX τY H) (hc : Commuting H) :
    coupling H = graphArray P (contrastMatrix z) := by
  simp only [coupling,s.expansion,sum_pair]
  simp only [pair_sum,Matrix.smul_kronecker,Matrix.kronecker_smul,Finset.smul_sum,smul_smul,graphArray,
    s.gram_real h hc,gramValue,Finset.sum_smul]
  conv =>
    lhs
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv =>
    lhs
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem Sectors.contrast_eq (s : Sectors H P z) (h : Interaction R τX τY H) (hc : Commuting H)
    (i j : I) :
    contrastMatrix z i i + contrastMatrix z j j - 2 * contrastMatrix z i j =
      ∑ a, ∑ b, Complex.normSq (z i a b - z j a b) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    s.gram_real h hc,s.gram_real h hc,s.gram_real h hc,two_mul]
  conv => lhs; rhs; rhs; rw [gramValue_symm]
  simp only [gramValue,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Complex.mul_conj,← Complex.star_def,star_sub,s.adjoint h hc,s.adjoint h hc]
  ring

theorem Sectors.contrast_pos (s : Sectors H P z) (h : Interaction R τX τY H) (hc : Commuting H)
    (i j : I) (hne : i ≠ j) :
    0 < contrastMatrix z i i + contrastMatrix z j j - 2 * contrastMatrix z i j := by
  rw [s.contrast_eq h hc]
  obtain ⟨a,b,hab⟩ := s.distinct i j hne
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  refine ⟨a,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨b,Finset.mem_univ _,Complex.normSq_pos.mpr (sub_ne_zero.mpr hab)⟩

end Holant.Channel.Mixing