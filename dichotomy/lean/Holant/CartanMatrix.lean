import Holant.CartanPair
import Holant.SharedSpace
import Mathlib.Analysis.Matrix.PosDef

/-! The compact real bracket on the occupied Hermitian tangent space. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan
open Matrix Channel Pauli.Change
open scoped MatrixOrder ComplexOrder
variable {X : Type} [Fintype X]

def br (A B : Op X) := Complex.I • (A * B - B * A)

theorem br_zero {A B : Op X} : br A B = 0 ↔ Commute A B := by
  simp [br,sub_eq_zero,Complex.I_ne_zero,Commute,SemiconjBy]

theorem br_skew (A B : Op X) : br A B = -br B A := by
  rw [br,br,← smul_neg,neg_sub]

theorem br_transpose (A B : Op X) : (br A B)ᵀ = br Bᵀ Aᵀ := by
  simp [br,Matrix.transpose_sub,Matrix.transpose_mul]

theorem br_hermitian {A B : Op X} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (br A B).IsHermitian := by
  rw [Matrix.IsHermitian,br,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha.eq,hb.eq,Complex.star_def,
    Complex.conj_I,neg_smul,← smul_neg,neg_sub]

theorem br_double {A B : Op X} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : br (br A B) A = 0) : br A B = 0 := by
  let C := br A B
  have hc : C.IsHermitian := br_hermitian ha hb
  have ht : trace (C * (A * B)) = trace (C * (B * A)) := by
    rw [← Matrix.mul_assoc,(br_zero.mp h).eq,Matrix.mul_assoc,trace_mul_comm A,Matrix.mul_assoc]
  have he : trace (C * Cᴴ) = 0 := by
    rw [hc.eq]
    change trace (C * (Complex.I • (A * B - B * A))) = 0
    rw [Matrix.mul_smul,Matrix.mul_sub,Matrix.trace_smul,Matrix.trace_sub,ht,sub_self,smul_zero]
  exact Matrix.self_mul_conjTranspose_eq_zero.mp
    ((Matrix.posSemidef_self_mul_conjTranspose C).trace_eq_zero_iff.mp he)

theorem br_commute {A B C : Op X} (ha : Commute A C) (hb : Commute B C) :
    Commute (br A B) C := by
  rw [Commute,SemiconjBy,br,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    (ha.mul_left hb).eq,(hb.mul_left ha).eq]

variable [DecidableEq X] {R : Set (Op X)} {ρ : Op X}
theorem br_mem (h : ∀ A ∈ R, ∀ B ∈ R, A * B ∈ R)
    {A B : Op X} (ha : A ∈ symmetries R ρ) (hb : B ∈ symmetries R ρ) :
    br A B ∈ symmetries R ρ :=
  ⟨(Mixing.tangent R).smul_mem _ (Mixing.tangent_bracket h ha.1 hb.1),
   br_hermitian ha.2.1 hb.2.1,br_commute ha.2.2 hb.2.2⟩

omit [DecidableEq X] in
theorem br_add (A B C : Op X) : br (A+B) C = br A C + br B C := by
  rw [br,br,br,Matrix.add_mul,Matrix.mul_add,← smul_add,add_sub_add_comm]

omit [DecidableEq X] in
theorem br_smul (r : ℝ) (A B : Op X) : br (r • A) B = r • br A B := by
  rw [br,br,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_comm]

omit [DecidableEq X] in
theorem br_add_right (A B C : Op X) : br A (B+C) = br A B + br A C := by
  rw [br,br,br,Matrix.mul_add,Matrix.add_mul,← smul_add,add_sub_add_comm]

omit [DecidableEq X] in
theorem br_smul_right (r : ℝ) (A B : Op X) : br A (r • B) = r • br A B := by
  rw [br,br,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,smul_comm]

set_option maxHeartbeats 600000 in
def compact (R : Set (Op X)) (ρ : Op X) (h : ∀ A ∈ R, ∀ B ∈ R, A * B ∈ R) :
    Brackets (symmetries R ρ) where
  op := LinearMap.mk₂ ℝ (fun (A B : symmetries R ρ) =>
      (⟨br A B,br_mem h A.property B.property⟩ : symmetries R ρ))
    (fun A B C => Subtype.ext (br_add A.val B.val C.val))
    (fun r A B => Subtype.ext (br_smul r A.val B.val))
    (fun A B C => Subtype.ext (br_add_right A.val B.val C.val))
    (fun r A B => Subtype.ext (br_smul_right r A.val B.val))
  skew _ _ := Subtype.ext (br_skew _ _)
  double A B he := Subtype.ext
    (br_double A.property.2.1 B.property.2.1 (congrArg Subtype.val he))
  central _ _ _ ha hb := Subtype.ext
    (br_zero.mpr (br_commute (br_zero.mp (congrArg Subtype.val ha))
      (br_zero.mp (congrArg Subtype.val hb))))

end Holant.Cartan
