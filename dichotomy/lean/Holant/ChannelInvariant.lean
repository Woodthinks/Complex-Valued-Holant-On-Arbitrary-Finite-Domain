import Holant.ChannelSymmetry

/-!
# Commuting coefficients on one wire or a paired wire

For Z = ∑ A ⊗ B, extending matrix multiplication to a linear map gives
π(Z) = ∑ AB. Invariance of Z makes π(Z) commute with the centralizer.
Expanding ∑ Δ(A) Δ(B) then shows that Z plus its exchange commutes with
every invariant coefficient. Symmetry removes the factor two.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable [Fintype X] [DecidableEq X]

def fuse : Op (X × X) →ₗ[ℂ] Op X where
  toFun M := Matrix.of fun i j => ∑ k, M (i,k) (k,j)
  map_add' M N := by ext; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext; simp [Finset.mul_sum]

omit [DecidableEq X] in
theorem fuse_pair (A B : Op X) : fuse (A ⊗ₖ B) = A * B := rfl

theorem fuse_equivariant (A : Op X) (M : Op (X × X)) :
    fuse (ad (total A) M) = ad A (fuse M) := by
  rw [block_expansion M]
  simp only [map_sum,ad_total,map_add,fuse_pair,ad_Leibniz]

theorem total_product (A B : Op X) :
    total A * total B = total (A * B) + (A ⊗ₖ B + B ⊗ₖ A) := by
  simp only [total,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul]
  abel

def liftTotal : Op (X × X) →ₗ[ℂ] Op (X × X) where
  toFun M := total (fuse M) + (M + exchange M)
  map_add' M N := by rw [map_add,map_add,total_add]; abel
  map_smul' c M := by rw [map_smul,map_smul,total_smul,smul_add,smul_add]; rfl

theorem liftTotal_pair (A B : Op X) : liftTotal (A ⊗ₖ B) = total A * total B := by
  change total (fuse (A ⊗ₖ B)) + (A ⊗ₖ B + exchange (A ⊗ₖ B)) = _
  rw [fuse_pair,exchange_pair,total_product]

variable {N : Op ((X × X) × Y)}

theorem fused_central {A : Op X} (ha : A ∈ centralizing N) (i j : Y) :
    ad (fuse (block N i j)) A = 0 := by
  rw [ad_swap,← fuse_equivariant,ha i j,map_zero,neg_zero]

theorem fused_total (i j : Y) {M : Op (X × X)} (hm : M ∈ commutatorPairs (centralizing N)) :
    ad (total (fuse (block N i j))) M = 0 := by
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨A,ha,B,hb,C,hc,D,hd,rfl⟩ := hx
    rw [ad_total,fused_central (centralizing_bracket ha hb),fused_central (centralizing_bracket hc hd),
      Matrix.zero_kronecker,Matrix.kronecker_zero,add_zero]
  | zero => rw [map_zero]
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul c _ _ ha => rw [map_smul,ha,smul_zero]

theorem lifted_commutes (i j : Y) {M : Op (X × X)}
    (hm : M ∈ commutatorPairs (centralizing N)) :
    ad (block N i j) (liftTotal M) = 0 := by
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨A,ha,B,hb,C,hc,D,hd,rfl⟩ := hx
    rw [liftTotal_pair,ad_Leibniz,ad_swap (block N i j),ad_swap (block N i j),
      centralizing_bracket ha hb i j,centralizing_bracket hc hd i j,neg_zero,
      Matrix.zero_mul,Matrix.mul_zero,add_zero]
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | smul c _ _ ha => rw [map_smul,map_smul,ha,smul_zero]

theorem invariant_commuting (hh : Nᴴ = N)
    (h : N ∈ blockIn Y (commutatorPairs (centralizing N))) : Commuting N := by
  intro i j k l
  apply ad_eq_zero.mp
  have he := lifted_commutes i j (h k l)
  change ad (block N i j) (total (fuse (block N k l)) + (block N k l + exchange (block N k l))) = 0
    at he
  rw [map_add,map_add,invariant_symmetric hh h,ad_swap (block N i j) (total _),
    fused_total k l (h i j),neg_zero,zero_add,← two_smul ℂ] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

variable [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable {R : TypedReturns β} {H : Op (X × Y)}

theorem Interaction.to_commuting (h : Interaction R τX τY H) (hn : H ≠ 0) :
    (∃ M : Op (X × Y), Interaction R τX τY M ∧ M ≠ 0 ∧ Commuting M) ∨
    ∃ M : Op ((X × X) × (Y × Y)), Interaction R (τX.pair τX) (τY.pair τY) M ∧ M ≠ 0 ∧ Commuting M := by
  by_cases hc : Commuting H
  · exact Or.inl ⟨H,h,hn,hc⟩
  obtain ⟨M,hm,hne,hp⟩ := h.commutator_projection hc
  exact Or.inr ⟨M,hm,hne,invariant_commuting hm.hermitian hp⟩

theorem gram_commuting [Nonempty X] {M : Op (X × X)} (hg : GramObstruction M)
    (hv : M ∈ R.gates (τX.pair τX)) :
    (∃ H : Op (X × X), Interaction R τX τX H ∧ H ≠ 0 ∧ Commuting H) ∨
    ∃ H : Op ((X × X) × (X × X)), Interaction R (τX.pair τX) (τX.pair τX) H ∧ H ≠ 0 ∧ Commuting H := by
  obtain ⟨H,hh,hn⟩ := gram_interaction R hg hv
  exact hh.to_commuting hn

end Holant.Channel.Mixing