import Holant.ChannelDerived

/-!
# Symmetry of invariant coefficient tensors

For a diagonally invariant tensor the trace pairing with [x,y] ⊗ z
equals that with z ⊗ [x,y]. Cycling the invariant pairing three times
proves this identity without an irreducible decomposition. Testing the
skew part against its own adjoint upgrades the identity to symmetry.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

def exchange : Op (X × X) →ₗ[ℂ] Op (X × X) := orderMap (Equiv.prodComm X X)

theorem exchange_pair (A B : Op X) : exchange (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact mul_comm _ _

theorem exchange_adjoint (M : Op (X × X)) : (exchange M)ᴴ = exchange Mᴴ := rfl

variable [Fintype X]

theorem exchange_test (A B : Op (X × X)) :
    trace (A * exchange B) = trace (exchange A * B) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.prodComm X X) _ _ fun i =>
    Fintype.sum_equiv (Equiv.prodComm X X) _ _ fun j => ?_
  rfl

theorem exchange_mem {T : Submodule ℂ (Op X)} {M : Op (X × X)}
    (hm : M ∈ commutatorPairs T) : exchange M ∈ commutatorPairs T := by
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨A,ha,B,hb,C,hc,D,hd,rfl⟩ := hx
    rw [exchange_pair]
    exact pair_member hc hd ha hb
  | zero => rw [map_zero]; exact (commutatorPairs T).zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (commutatorPairs T).add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact (commutatorPairs T).smul_mem c ha

variable [DecidableEq X]

theorem trace_slide {A : Op X} {M : Op (X × X)} (ha : ad (total A) M = 0) (B C : Op X) :
    trace ((ad A B ⊗ₖ C) * M) + trace ((B ⊗ₖ ad A C) * M) = 0 := by
  rw [← Matrix.trace_add,← Matrix.add_mul,← ad_total,ad_swap,Matrix.neg_mul,Matrix.trace_neg,
    ← ad_slide,ha,Matrix.mul_zero,Matrix.trace_zero,neg_zero]

theorem trace_cycle_left {A : Op X} {M : Op (X × X)} (ha : ad (total A) M = 0)
    (B C : Op X) : trace ((ad A B ⊗ₖ C) * M) = trace ((B ⊗ₖ ad C A) * M) := by
  have h := trace_slide ha B C
  rw [ad_swap A C,show B ⊗ₖ (-ad C A) = -(B ⊗ₖ ad C A) by
    ext ⟨i,j⟩ ⟨k,l⟩; exact mul_neg _ _,Matrix.neg_mul,Matrix.trace_neg,← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

theorem trace_cycle_right {A : Op X} {M : Op (X × X)} (ha : ad (total A) M = 0)
    (B C : Op X) : trace ((B ⊗ₖ ad A C) * M) = trace ((ad B A ⊗ₖ C) * M) := by
  have h := trace_slide ha B C
  rw [ad_swap A B,show (-ad B A) ⊗ₖ C = -(ad B A ⊗ₖ C) by
    ext ⟨i,j⟩ ⟨k,l⟩; exact neg_mul _ _,Matrix.neg_mul,Matrix.trace_neg,add_comm,← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

theorem trace_exchange {A B C : Op X} {M : Op (X × X)}
    (ha : ad (total A) M = 0) (hb : ad (total B) M = 0) (hc : ad (total C) M = 0) :
    trace ((ad A B ⊗ₖ C) * M) = trace ((C ⊗ₖ ad A B) * M) := by
  rw [trace_cycle_left ha,trace_cycle_right hc,trace_cycle_left hb]

variable {N : Op ((X × X) × Y)}

theorem skew_orthogonal (i j : Y) {M : Op (X × X)}
    (hm : M ∈ commutatorPairs (centralizing N)) :
    trace (M * (block N i j - exchange (block N i j))) = 0 := by
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨A,ha,B,hb,C,hc,D,hd,rfl⟩ := hx
    rw [Matrix.mul_sub,Matrix.trace_sub,exchange_test,exchange_pair,sub_eq_zero]
    exact trace_exchange (ha i j) (hb i j) (centralizing_bracket hc hd i j)
  | zero => rw [Matrix.zero_mul,Matrix.trace_zero]
  | add _ _ _ _ ha hb => rw [Matrix.add_mul,Matrix.trace_add,ha,hb,add_zero]
  | smul c _ _ ha => rw [Matrix.smul_mul,Matrix.trace_smul,ha,smul_zero]

theorem invariant_symmetric (hh : Nᴴ = N)
    (h : N ∈ blockIn Y (commutatorPairs (centralizing N))) (i j : Y) :
    exchange (block N i j) = block N i j := by
  symm
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply skew_orthogonal i j
  rw [Matrix.conjTranspose_sub,exchange_adjoint,← block_star,hh]
  exact (commutatorPairs _).sub_mem (h j i) (exchange_mem (h j i))

end Holant.Channel.Mixing