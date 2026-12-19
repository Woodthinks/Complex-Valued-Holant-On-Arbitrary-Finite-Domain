import Holant.ClassicalNormalBlocks

/-!
# Matched sectors of a controlled state

The control projectors may have arbitrary ranks and a common inactive
complement. The two normalized conditional channels preserve each
matched sector, including its multiplicity factor.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {A B X Y I : Type} [Fintype I]

structure Sectors (E : I → Op A) [Fintype A] : Prop where
  adj : ∀ i, (E i)ᴴ = E i
  idem : ∀ i, E i * E i = E i
  orth : ∀ i j, i ≠ j → E i * E j = 0
  live : ∀ i, E i ≠ 0

variable {E : I → Op A} {F : I → Op B} {R : I → Op (X × Y)}

omit [Fintype I] in
theorem Sectors.dual [Fintype A] (h : Sectors E) : Sectors (fun i => (E i)ᵀ) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i j hij => ?_, fun i he => h.live i ?_⟩
  · exact congrArg Matrix.transpose (h.adj i)
  · rw [← Matrix.transpose_mul,h.idem]
  · rw [← Matrix.transpose_mul,h.orth _ _ (Ne.symm hij),Matrix.transpose_zero]
  · simpa using congrArg Matrix.transpose he

omit [Fintype I] in
theorem Sectors.weight [Fintype A] (h : Sectors E) (i : I) :
    ∃ d : ℝ, 0 < d ∧ trace (E i) = (d : ℂ) := by
  have ht := (Matrix.posSemidef_self_mul_conjTranspose (E i)).trace_nonneg
  rw [h.adj,h.idem] at ht
  have hn : trace ((E i)ᴴ * E i) ≠ 0 :=
    fun he => h.live _ (trace_conjTranspose_mul_self_eq_zero_iff.mp he)
  rw [h.adj,h.idem] at hn
  obtain ⟨hre,him⟩ := Complex.nonneg_iff.mp ht
  have he : trace (E i) = ((trace (E i)).re : ℂ) := Complex.ext rfl him.symm
  exact ⟨_,hre.lt_of_ne (by intro hz; exact hn (by rw [he,← hz,Complex.ofReal_zero])),he⟩

theorem of_resolution [Fintype A] [DecidableEq A] (h : Register.Resolution E) :
    Sectors E := ⟨h.adj,h.idem,h.orth,h.nz⟩

def splice (E : Op A) (F : Op B) (R : Op (X × Y)) : Op ((A × X) × (B × Y)) :=
  ((E ⊗ₖ F) ⊗ₖ R).submatrix (Mixing.weave A X B Y) (Mixing.weave A X B Y)

def direct (E : I → Op A) (F : I → Op B) (R : I → Op (X × Y)) :=
  ∑ i, splice (E i) (F i) (R i)

omit [Fintype I] in
theorem contract [Fintype B] [Fintype Y] (P : Op A) (Q : Op B) (H : Op (X × Y))
    (J : Op B) (D : Op Y) :
    contraction (splice P Q H) (J ⊗ₖ D) = trace (Qᵀ * J) • (P ⊗ₖ contraction H D) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [splice,contraction,Matrix.of_apply,Fintype.sum_prod_type,Matrix.submatrix_apply,
    Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  change P a b * Q k j * H (x,t) (y,s) * (J k j * D t s) = _
  ring

theorem contract_direct [Fintype B] [Fintype Y] (J : Op B) (D : Op Y) :
    contraction (direct E F R) (J ⊗ₖ D) =
      ∑ i, trace ((F i)ᵀ * J) • (E i ⊗ₖ contraction (R i) D) := by
  have hh : contraction (direct E F R) (J ⊗ₖ D) =
      ∑ i, contraction (splice (E i) (F i) (R i)) (J ⊗ₖ D) := by
    ext p q
    simp only [contraction,direct,Matrix.sum_apply,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i (j : B × Y) =>
      ∑ k, splice (E i) (F i) (R i) (p,k) (q,j) * (J ⊗ₖ D) k j)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [hh,contract]

variable {K L : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
  [Fintype K] [Fintype L]
  {V : K → Matrix (A × X) (B × Y) ℂ} {W : L → Matrix X Y ℂ}

omit [Fintype X] [Fintype A] [DecidableEq A] [DecidableEq X]
    [DecidableEq B] [DecidableEq Y] in
theorem restrict_apply (hF : Sectors F) (hv : choi V = direct E F R)
    (i : I) {r : ℂ} (hi : R i = r • choi W) (D : Op Y) :
    applyK V ((F i)ᵀ ⊗ₖ D) = E i ⊗ₖ ((trace (F i) * r) • applyK W D) := by
  rw [← contraction_choi,hv,contract_direct,Finset.sum_eq_single i]
  · have he : contraction (r • choi W) D = r • applyK W D := by
      rw [← contraction_choi]
      ext x y
      simp only [contraction,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [← Matrix.transpose_mul,hF.idem,Matrix.trace_transpose,hi,he,Matrix.kronecker_smul,
      Matrix.kronecker_smul,smul_smul]
  · intro j _ hji
    rw [← Matrix.transpose_mul,hF.orth _ _ (Ne.symm hji),Matrix.transpose_zero,
      Matrix.trace_zero,zero_smul]
  · simp

omit [DecidableEq A] in
theorem restrict_sigma (hE : Sectors E) (hv : choi V = direct E F R)
    (i : I) {r : ℂ} (hi : R i = r • choi W) :
    sigma V * (E i ⊗ₖ (1 : Op X)) = E i ⊗ₖ ((trace (F i) * r) • sigma W) := by
  rw [sigma,← contraction_choi,hv,← Matrix.one_kronecker_one,contract_direct,
    Matrix.sum_mul,Finset.sum_eq_single i]
  · have he : contraction (r • choi W) 1 = r • sigma W := by
      rw [sigma,← contraction_choi]
      ext x y
      simp only [contraction,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Matrix.mul_one,Matrix.trace_transpose,hi,he,Matrix.smul_mul,← Matrix.mul_kronecker_mul,
      hE.idem,Matrix.mul_one,Matrix.kronecker_smul,Matrix.kronecker_smul,smul_smul]
  · intro j _ hji
    rw [Matrix.smul_mul,← Matrix.mul_kronecker_mul,hE.orth _ _ hji,Matrix.zero_kronecker,smul_zero]
  · simp

theorem indexed (hE : Sectors E) (hF : Sectors F) (hv : choi V = direct E F R)
    (i : I) {r : ℝ} (hr : 0 < r) (hi : R i = (r : ℂ) • choi W) (D : Op Y) :
    ambientPhi V ((F i)ᵀ ⊗ₖ D) = E i ⊗ₖ ambientPhi W D := by
  obtain ⟨d,hd,he⟩ := hF.weight i
  apply normalize_block (mul_pos hd hr) (hE.adj i) (hE.idem i)
  · rw [Complex.ofReal_mul,← he]
    exact restrict_sigma hE hv i hi
  intro T
  rw [Complex.ofReal_mul,← he]
  exact restrict_apply hF hv i hi T

end Conditional

end Holant.Pauli

