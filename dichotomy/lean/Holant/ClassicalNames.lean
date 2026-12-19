import Holant.ClassicalProjection

/-!
# A register of distinct nonzero supports

Retain two copies of a controlled projection, trace out the old
register and take the zeroth supported power. The resulting equality
gate has exactly one term per distinct nonzero projection. In
particular no choice of representatives must be physically available.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Conditional

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X] {E : I → Op A} {M : I → Op X}

abbrev Name (M : I → Op X) := {P : Set.range M // P.val ≠ 0}

def named (M : I → Op X) (p : Name M) : Op X := p.val.val

omit [Fintype I] [Fintype X] in
theorem named_exists (p : Name M) : ∃ i, M i = named M p := p.val.property

omit [Fintype I] [Fintype X] in
theorem named_live (p : Name M) : named M p ≠ 0 := p.property

omit [Fintype I] [Fintype X] in
theorem named_injective (M : I → Op X) : Function.Injective (named M) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

omit [Fintype I] in
theorem named_sectors (hp : ∀ i, (M i).PosSemidef) (hs : ∀ i, M i * M i = M i)
    (ha : ∀ i j, M i = M j ∨ M i * M j = 0) : Sectors (named M) := by
  refine ⟨fun p => ?_,fun p => ?_,fun p q hpq => ?_,named_live⟩
  · obtain ⟨i,hi⟩ := named_exists p
    rw [← hi,(hp i).isHermitian.eq]
  · obtain ⟨i,hi⟩ := named_exists p
    rw [← hi,hs]
  obtain ⟨i,hi⟩ := named_exists p
  obtain ⟨j,hj⟩ := named_exists q
  rw [← hi,← hj]
  exact (ha i j).resolve_left fun he => hpq (named_injective M (hi.symm.trans (he.trans hj)))

omit [Fintype I] in
theorem Sectors.square (h : Sectors E) : Sectors (fun i => E i ⊗ₖ E i) where
  adj i := by rw [Matrix.conjTranspose_kronecker,h.adj]
  idem i := by rw [← Matrix.mul_kronecker_mul,h.idem]
  orth i j hji := by rw [← Matrix.mul_kronecker_mul,h.orth i j hji,Matrix.zero_kronecker]
  live i := Register.kronecker_ne (h.live i) (h.live i)

theorem Sectors.support (h : Sectors E) (w : I → ℂ) (hw : ∀ i, w i ≠ 0) :
    SupportOf (∑ i, w i • E i) (∑ i, E i) where
  hermitian := by rw [Matrix.conjTranspose_sum]; simp only [h.adj]
  fixed := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Matrix.mul_smul,h.idem]
    intro j _ hji
    rw [Matrix.mul_smul,h.orth _ _ hji.symm,smul_zero]
  kernel B hb := by
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrArg (fun U : Op A => E i * U) hb
    change E i * ((∑ j, w j • E j) * B) = E i * 0 at hi
    rw [Matrix.mul_zero,← Matrix.mul_assoc,Matrix.mul_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Matrix.mul_smul,h.idem,Matrix.smul_mul] at hi
    · exact (smul_eq_zero.mp hi).resolve_left (hw i)
    intro j _ hji
    rw [Matrix.mul_smul,h.orth _ _ hji.symm,smul_zero]

def multiplicity (E : I → Op A) (M : I → Op X) (p : Name M) : ℂ :=
  ∑ i : {i // Set.rangeFactorization M i = p.val}, trace (E i.val)

theorem multiplicity_pos (h : Sectors E) (p : Name M) : 0 < multiplicity E M p := by
  obtain ⟨i,hi⟩ := named_exists p
  exact Finset.sum_pos' (fun i _ => (h.strict i.val).le)
    ⟨⟨i,Subtype.ext hi⟩,Finset.mem_univ _,h.strict i⟩

theorem weight_of_trace (E : I → Op A) (M : I → Op X) :
    right (Register.control E (fun i => M i ⊗ₖ M i)) =
      ∑ p : Name M, multiplicity E M p • (named M p ⊗ₖ named M p) := by
  rw [Register.control,right_sum,← Fintype.sum_fiberwise (Set.rangeFactorization M)]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Set.range M => p.val ≠ 0)]
  have he (p : Set.range M) :
      (∑ x : {i // Set.rangeFactorization M i = p}, right (E x.val ⊗ₖ (M x.val ⊗ₖ M x.val))) =
        (∑ x : {i // Set.rangeFactorization M i = p}, trace (E x.val)) • (p.val ⊗ₖ p.val) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : M x.val = p.val := congrArg Subtype.val x.property
    rw [hx,right_tensor]
  have hi (p : {p : Set.range M // ¬p.val ≠ 0}) : p.val.val = 0 := not_not.mp p.property
  simp_rw [he]
  have hz : (∑ p : {p : Set.range M // ¬p.val ≠ 0},
      (∑ x : {i // Set.rangeFactorization M i = p.val}, trace (E x.val)) • (p.val.val ⊗ₖ p.val.val)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hi,Matrix.zero_kronecker,smul_zero]
  rw [hz,add_zero]
  rfl

end Conditional

end Holant.Pauli

