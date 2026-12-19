import Holant.ChannelFlagWalkUnit

/-! Restricting and composing matrix passages with a scalar discrepancy. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset Gauge Pauli Pauli.FiniteForm
open scoped Classical


variable {P Q R X Y Z : Type}
  [Fintype P] [Fintype Q] [Fintype R] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- A map flows in the direction of a walk. The matrix of the tensor acts
on columns in the opposite direction, hence the transpose. -/
def Through (U : Matrix P X ℂ) (V : Matrix Q Y ℂ) (L : Matrix P Q ℂ)
    (A : Map ℂ X Y) : Prop :=
  ∃ c : ℂ,c ≠ 0 ∧ L * V = c • (U * A.valᵀ)

namespace Through
variable {U : Matrix P X ℂ} {V : Matrix Q Y ℂ} {W : Matrix R Z ℂ} {L : Matrix P Q ℂ}
  {M : Matrix Q R ℂ} {A : Map ℂ X Y} {B : Map ℂ Y Z}

omit [Fintype P] in
theorem comp (h : Through U V L A) (k : Through V W M B) :
    Through U W (L * M) (B.comp A) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,r⟩ := k
  refine ⟨b*a,mul_ne_zero hb ha,?_⟩
  change L * M * W = _ • (U * (B.val * A.val)ᵀ)
  rw [Matrix.mul_assoc,r,Matrix.mul_smul,← Matrix.mul_assoc,e,Matrix.smul_mul,
    Matrix.transpose_mul,Matrix.mul_assoc,smul_smul]

theorem reverse [DecidableEq Q] (h : Through U V L A) {M : Matrix Q P ℂ}
    {b : ℂ} (hb : b ≠ 0) (he : M * L = b • 1) : Through V U M A.inv := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨c⁻¹*b,mul_ne_zero (inv_ne_zero hc) hb,?_⟩
  have r : U = c⁻¹ • (L * V * A.backᵀ) := by
    rw [e,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.transpose_mul,A.back_val,
      Matrix.transpose_one,Matrix.mul_one,inv_smul_smul₀ hc]
  change M * U = _ • (V * A.backᵀ)
  rw [r,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.smul_mul,
    Matrix.one_mul,Matrix.smul_mul,smul_smul]

theorem power [DecidableEq P] {L : Op P} {A : Map ℂ X X} (h : Through U U L A)
    (hu : Uᴴ * U = 1) {n : ℕ} {b : ℂ} (he : L ^ n = b • 1) :
    ∃ a : ℂ,A.val ^ n = a • 1 := by
  obtain ⟨c,hc,e⟩ := h
  have p (m : ℕ) : L ^ m * U = c ^ m • (U * (A.val ^ m)ᵀ) := by
    induction m with
    | zero => rw [pow_zero,pow_zero,pow_zero,Matrix.transpose_one,
        Matrix.mul_one,Matrix.one_mul,one_smul]
    | succ m ih =>
      rw [pow_succ L,pow_succ' A.val,pow_succ' c,Matrix.mul_assoc,e,Matrix.mul_smul,← Matrix.mul_assoc,ih,
        Matrix.smul_mul,smul_smul,Matrix.mul_assoc,Matrix.transpose_mul]
  have r := congrArg (fun Y => Uᴴ * Y) (p n)
  rw [he,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hu,
    Matrix.mul_smul,← Matrix.mul_assoc,hu,Matrix.one_mul] at r
  refine ⟨(c ^ n)⁻¹ * b,?_⟩
  apply Matrix.transpose_injective
  rw [Matrix.transpose_smul,Matrix.transpose_one,← smul_smul,
    r,inv_smul_smul₀ (pow_ne_zero n hc)]

end Through
end Holant.Channel.Filtration.Link
