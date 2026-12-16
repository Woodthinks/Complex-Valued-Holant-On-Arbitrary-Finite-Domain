import Holant.ChannelCommutator

/-!
# A four-wire interaction from noncommuting coefficients

The nested commutator is a tangent operation. Keeping two coefficients
on its right, its left block is a sum of tensor products of commutators.
A swap pairing detects every nonzero commutator as a strictly positive
squared norm with a common minus sign.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def nested (H : Op (X × Y)) :=
  ad (onFirstPair H) (ad (onSecondPair H) (coupling H ⊗ₖ (1 : Op (Y × Y))))

omit [Fintype X] [Fintype Y] in
theorem firstPair_star (H : Op (X × Y)) : (onFirstPair H)ᴴ = onFirstPair Hᴴ := by
  simp only [onFirstPair,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

omit [Fintype X] [Fintype Y] in
theorem secondPair_star (H : Op (X × Y)) : (onSecondPair H)ᴴ = onSecondPair Hᴴ := by
  simp only [onSecondPair,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem nested_block (H : Op (X × Y)) (i j k l : Y) :
    block (nested H) (i,k) (j,l) =
      ad (block H i j ⊗ₖ (1 : Op X))
        (ad ((1 : Op X) ⊗ₖ block H k l) (coupling H)) := by
  rw [nested,ad_def,block_sub,block_mul,block_mul]
  simp only [Fintype.sum_prod_type,onFirstPair_block,block_ad_local,onSecondPair_block]
  have hz (A : Op (X × X)) : ad 0 A = 0 := by
    rw [ad_def,Matrix.zero_mul,Matrix.mul_zero,sub_self]
  simp [apply_ite (fun M => ad M (coupling H)),hz,ite_mul,mul_ite,ad_def]

theorem nested_expansion (H : Op (X × Y)) (i j k l : Y) :
    block (nested H) (i,k) (j,l) =
      ∑ a, ∑ b, ad (block H i j) (block H a b) ⊗ₖ ad (block H k l) (block H b a) := by
  rw [nested_block]
  simp only [coupling,map_sum,ad_second,ad_first]

variable {R : TypedReturns β} {H : Op (X × Y)}

theorem Interaction.nested_hermitian (h : Interaction R τX τY H) :
    (nested H)ᴴ = nested H := by
  rw [nested,ad_star,ad_star,firstPair_star,secondPair_star,h.hermitian,
    Matrix.conjTranspose_kronecker,h.coupling_star,Matrix.conjTranspose_one,map_neg,neg_neg]

theorem Interaction.nested_first (h : Interaction R τX τY H) : left (nested H) = 0 := by
  have hs : ∑ k, (1 : Op X) ⊗ₖ block H k k = 0 := by
    change ∑ k, pairRight X (block H k k) = 0
    rw [← map_sum,← block_left,h.first,map_zero]
  rw [block_left,Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [nested_block]
  rw [← map_sum,← ad_sum,hs,ad_def (0 : Op (X × X)),Matrix.zero_mul,Matrix.mul_zero,
    sub_self,map_zero]

theorem nested_second (H : Op (X × Y)) : right (nested H) = 0 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [block_right,nested_block,ad_trace,Matrix.zero_apply]

theorem Interaction.nested_interaction [Nonempty Y] (h : Interaction R τX τY H) :
    Interaction R (τX.pair τX) (τY.pair τY) (nested H) :=
  ⟨tangent_ad (tangent_onFirstPair h.infinitesimal)
      (tangent_ad (tangent_onSecondPair h.infinitesimal) (R.onLeft _ h.contract.infinitesimal)),
    h.nested_hermitian,h.nested_first,nested_second H⟩

theorem Interaction.nested_test (h : Interaction R τX τY H) (i j : Y) :
    swapTest (block (nested H) (i,j) (j,i)) =
      -(∑ a, ∑ b, trace (ad (block H i j) (block H a b) *
        (ad (block H i j) (block H a b))ᴴ)) := by
  simp only [nested_expansion,map_sum,swap_pair,ad_star,h.adjoint,Matrix.mul_neg,Matrix.trace_neg,
    Finset.sum_neg_distrib,neg_neg]

theorem Interaction.test_nonzero (h : Interaction R τX τY H) (hn : ¬Commuting H) :
    ∃ p q : Y × Y, swapTest (block (nested H) p q) ≠ 0 := by
  unfold Commuting at hn
  push Not at hn
  obtain ⟨i,j,k,l,hk⟩ := hn
  refine ⟨(i,j),(j,i),?_⟩
  rw [h.nested_test,neg_ne_zero]
  intro hz
  have hp (a b : Y) := Matrix.posSemidef_self_mul_conjTranspose
    (ad (block H i j) (block H a b))
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg (fun b _ => (hp a b).trace_nonneg))).mp hz k (Finset.mem_univ _)
  have hu := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => (hp k b).trace_nonneg)).mp ht l (Finset.mem_univ _)
  exact hk (ad_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp
    ((hp k l).trace_eq_zero_iff.mp hu)))

end Holant.Channel.Mixing