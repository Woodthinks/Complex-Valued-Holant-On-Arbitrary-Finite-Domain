import Holant.MachineFuseExpectation
import Holant.MachineFusePartner
import Holant.ClassicalPairMass

/-!
# Transport through the coefficient matrix of a pure pair
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Paired
open Matrix Channel Slot
open scoped Kronecker ComplexOrder
variable {X A B : Type} [Fintype A] [Fintype B]

theorem image_trace (W : Matrix A B ℂ) (M : Op A) (N : Op B) :
    trace (vecMulVec (fun p => W p.1 p.2) (star (fun p => W p.1 p.2)) * (M ⊗ₖ N)) =
      trace (N * (Wᴴ * M * W)ᵀ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec_apply,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Pi.star_apply,Matrix.transpose_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} {i j : I} (Q : Paired f i j)

include Q in
theorem normalize (hr : reduced f (Bundle.one D i) = (Fintype.card (D i) : ℂ)⁻¹ • (1 : Op (D i))) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • Q.W) * (c • Q.W)ᴴ = 1 ∧ (c • Q.W)ᴴ * (c • Q.W) = 1 := by
  let z := (Fintype.card (D i) : ℂ) * Q.weight
  have hp : 0 < z := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) Q.positive
  obtain ⟨hre,him⟩ := Complex.nonneg_iff.mp hp.le
  let c : ℂ := Real.sqrt z.re
  have hs : c ^ 2 = z := by
    unfold c
    rw [← Complex.ofReal_pow,Real.sq_sqrt hre]
    exact Complex.ext rfl him
  have hc : c ≠ 0 := fun h => hp.ne' (by rw [← hs,h]; simp)
  have he : star c = c := by simp [c]
  have hw : (c • Q.W) * (c • Q.W)ᴴ = 1 := by
    rw [Matrix.conjTranspose_smul,he,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,
      show c ^ 2 = (Fintype.card (D i) : ℂ) * Q.weight from hs,
      ← smul_smul,← Q.first_image,hr,smul_inv_smul₀ Splitting.card_ne]
  exact ⟨c,hc,hw,(Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ
    (Fintype.card_congr Q.align)).mp hw⟩

variable [Fintype X] {V : Matrix X (Config D) ℂ}

theorem transfer (hv : Vᴴ * V = 1) {c : ℂ} (hc : c ≠ 0) (M : Op (D i)) (N : Op (D j)) :
    trace (Slot.action (chart V j) N *
      (expand V (vecMulVec f (star f)) * Slot.action (chart V i) M)) =
    trace (N * ((Q.weight / (star c * c)) • ((c • Q.W)ᴴ * M * (c • Q.W))ᵀ)) := by
  rw [Hilbert.two_seen Q.distinct f hv,Q.image,Matrix.smul_mul,Matrix.trace_smul,
    image_trace,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul (Q.Wᴴ * M),
    Matrix.transpose_smul,Matrix.transpose_smul,smul_smul,smul_smul,
    mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (star_ne_zero.mpr hc) hc),Matrix.mul_smul,Matrix.trace_smul]

end Holant.Pauli.Change.Paired
