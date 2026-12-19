import Holant.ClassicalKet

/-!
# Full-support registered marginals

For a positive definite density D the equality case of the unitary trace
bound is scalar. The translated expectation test thus kills every
nonidentity Pauli coefficient and forces D to be maximally mixed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix Quadratic ClassicalSum
open scoped MatrixOrder ComplexOrder

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] [AddCommGroup G]

namespace Projective

omit [Nonempty X] [DecidableEq X] in
theorem weighted_zero {D A : Op X} (hd : D.PosDef) (ht : trace (Aᴴ * D * A) = 0) :
    A = 0 := by
  have he := (hd.posSemidef.conjTranspose_mul_mul_same A).trace_eq_zero_iff.mp ht
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec]
  by_contra hv
  have hp := hd.dotProduct_mulVec_pos hv
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,he,Matrix.zero_mulVec,dotProduct_zero] at hp
  exact lt_irrefl _ hp

omit [Nonempty X] in
theorem weighted_equality {D A : Op X} (hd : D.PosDef) (ht : trace D = 1)
    (ha : Aᴴ * A = 1) (he : Complex.normSq (trace (D*A)) = 1) :
    A = trace (D*A) • (1 : Op X) := by
  let c := trace (D*A)
  have hc : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,show Complex.normSq c = 1 from he,Complex.ofReal_one]
  have ht' : trace (Aᴴ * D) = star c := by
    unfold c
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hd.isHermitian.eq]
  have ht'' : trace (Aᴴ * D * A) = 1 := by
    rw [Matrix.trace_mul_cycle,mul_eq_one_comm.mp ha,Matrix.one_mul,ht]
  apply sub_eq_zero.mp
  apply weighted_zero hd
  change trace ((A - c • (1 : Op X))ᴴ * D * (A-c • (1 : Op X))) = 0
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,ht'',ht',ht]
  change 1 - star c * c - c * (star c - star c * 1) = 0
  rw [mul_one,mul_comm (star c),hc,sub_self,sub_self,mul_zero,sub_zero]

variable (T : Projective X G)

omit [Nonempty X] in
theorem zero_line : ∃ c : ℂ, T.U 0 = c • (1 : Op X) := by
  obtain ⟨c,_,he⟩ := T.closed 0 0
  refine ⟨c,?_⟩
  have hf := congrArg (fun A => (T.U 0)ᴴ * A) he
  rw [← Matrix.mul_assoc,T.unit,Matrix.one_mul,zero_add,Matrix.mul_smul,T.unit] at hf
  exact hf

def weight (D : Op X) (g : G) := Complex.normSq (trace (D * T.U g))

def DensityTest (D : Op X) := Tested (fun g h => T.weight D (g+h))

theorem origin {D : Op X} (ht : trace D = 1) : T.weight D 0 = 1 := by
  obtain ⟨c,he⟩ := T.zero_line
  have hu := T.unit 0
  rw [he,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,smul_smul] at hu
  have hc : star c * c = 1 :=
    smul_left_injective ℂ (show (1 : Op X) ≠ 0 from one_ne_zero) (hu.trans (one_smul _ _).symm)
  rw [weight,he,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul,ht,mul_one]
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj,Complex.ofReal_one,mul_comm]
  exact hc

theorem vanishing {D : Op X} (hd : D.PosDef) (ht : trace D = 1) (h : T.DensityTest D)
    {g : G} (hg : g ≠ 0) : trace (D * T.U g) = 0 := by
  by_contra hn
  have he := positive_is_one (z := T.weight D) (fun _ => Complex.normSq_nonneg _)
    (T.origin ht) (Tested.translated h) (x := g) (Complex.normSq_eq_zero.not.mpr hn)
  have hf := T.off g hg
  rw [weighted_equality hd ht (T.unit g) he,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one] at hf
  exact mul_ne_zero hn (Splitting.card_ne (X := X)) hf

theorem scalar_of_vanishing {D : Op X} (ht : trace D = 1)
    (h : ∀ g ≠ 0, trace (D * T.U g) = 0) :
    D = (Fintype.card X : ℂ)⁻¹ • (1 : Op X) := by
  have he (g : G) : trace (D * T.U g) =
      trace (((Fintype.card X : ℂ)⁻¹ • (1 : Op X)) * T.U g) := by
    rw [Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
    by_cases hg : g = 0
    · obtain ⟨c,hc⟩ := T.zero_line
      rw [hg,hc,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_smul,
        smul_eq_mul,smul_eq_mul,ht,Matrix.trace_one,mul_one,mul_left_comm,
        inv_mul_cancel₀ (Splitting.card_ne (X := X)),mul_one]
    · rw [h g hg,T.off _ hg,mul_zero]
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  obtain ⟨E,hE⟩ := T.basis
  rw [← E.sum_repr A,Matrix.mul_sum,Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [hE,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,he]

theorem flat {D : Op X} (hd : D.PosDef) (ht : trace D = 1) (h : T.DensityTest D) :
    D = (Fintype.card X : ℂ)⁻¹ • (1 : Op X) :=
  T.scalar_of_vanishing ht (fun _ hg => T.vanishing hd ht h hg)

end Projective

end Holant.Pauli

