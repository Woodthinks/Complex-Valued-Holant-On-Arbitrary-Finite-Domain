import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic.Ring

/-! The Weyl basis in the equality coordinates of Section 7. The field
indexes states. All matrix calculations are in characteristic zero. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Weyl
open Matrix
open scoped ComplexConjugate
variable {D : Type} [Field D] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem trace_character (D : Type) [Field D] [Fintype D]
    [Algebra (ZMod (ringChar D)) D] [NeZero (ringChar D)] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (ringChar D)) :
    ((AddChar.zmodChar (ringChar D) hζ.pow_eq_one).compAddMonoidHom
      (Algebra.trace (ZMod (ringChar D)) D).toAddMonoidHom).IsPrimitive := by
  have h := AddChar.zmodChar_primitive_of_primitive_root _ hζ
  apply AddChar.IsPrimitive.of_ne_one
  obtain ⟨a,ha⟩ := FiniteField.trace_to_zmod_nondegenerate D one_ne_zero
  rw [one_mul] at ha
  exact AddChar.ne_one_iff.mpr ⟨a,fun e =>
    ha ((h.zmod_char_eq_one_iff _ (Algebra.trace (ZMod (ringChar D)) D a)).mp e)⟩

omit [DecidableEq D] in
theorem character (D : Type) [Field D] [Fintype D] :
    ∃ ψ : AddChar D ℂ, ψ.IsPrimitive := by
  let _ := ZMod.algebra D (ringChar D)
  let _ : NeZero (ringChar D) := ⟨(CharP.char_is_prime D _).ne_zero⟩
  exact ⟨_,trace_character D (Complex.isPrimitiveRoot_exp _ (NeZero.ne _))⟩

variable (ψ : AddChar D ℂ)

omit [Fintype D] [DecidableEq D] in
theorem nonzero (x : D) : ψ x ≠ 0 := by
  have h : ψ x * ψ (-x) = 1 := by rw [← ψ.map_add_eq_mul,add_neg_cancel,ψ.map_zero_eq_one]
  exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)

omit [DecidableEq D] in
theorem conjugate (x : D) : conj (ψ x) = ψ (-x) := by
  rw [AddChar.starComp_apply (CharP.char_is_prime D _).pos,AddChar.inv_apply]

def W (a b : D) : Matrix D D ℂ :=
  Matrix.of fun i j => if i = j+a then ψ (b*j) else 0

omit [Fintype D] in
theorem identity : W ψ 0 0 = 1 := by
  ext i j
  simp [W,Matrix.one_apply]

theorem product (a b c e : D) :
    W ψ a b * W ψ c e = ψ (b*c) • W ψ (a+c) (b+e) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [W,Matrix.of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,Matrix.smul_apply,smul_eq_mul]
  rw [show j+c+a = j+(a+c) by ring]
  split
  · rw [← ψ.map_add_eq_mul,← ψ.map_add_eq_mul]
    congr 1
    ring
  · simp

omit [Fintype D] in
theorem transpose (a b : D) : (W ψ a b)ᵀ = ψ (-a*b) • W ψ (-a) b := by
  ext i j
  simp only [transpose_apply,W,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_ite,mul_zero]
  by_cases h : j = i+a
  · subst j
    rw [ite_eq_left rfl,show i+a+ -a = i by ring,ite_eq_left rfl,← ψ.map_add_eq_mul]
    congr 1
    ring
  · have hn : i ≠ j+ -a := by
      intro e
      rw [e] at h
      exact h (by ring)
    simp [h,hn]

theorem trace_rule (hψ : ψ.IsPrimitive) (a b : D) :
    trace (W ψ a b) = if a = 0 ∧ b = 0 then (Fintype.card D : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst a
    simp only [Matrix.trace,Matrix.diag_apply,W,Matrix.of_apply,add_zero, ↓reduceIte,
      true_and]
    simpa only [mul_comm b, Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift b hψ
  · simp [Matrix.trace,W,ha]

theorem cap (hψ : ψ.IsPrimitive) (a b c e : D) :
    trace ((W ψ a b)ᵀ * W ψ c e) =
      if a=c ∧ b= -e then (Fintype.card D : ℂ) else 0 := by
  rw [transpose,Matrix.smul_mul,product,trace_smul,trace_smul,trace_rule ψ hψ,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← ψ.map_add_eq_mul]
  have ha : -a+c=0 ↔ a=c := by rw [neg_add_eq_zero]
  simp only [ha,add_eq_zero_iff_eq_neg]
  by_cases h : a=c
  · subst c
    rw [show -a*b+b*a=0 by ring,ψ.map_zero_eq_one,one_mul]
  · simp [h]

theorem inverse (a b : D) :
    W ψ a b * (W ψ a (-b))ᵀ = 1 := by
  rw [transpose, Matrix.mul_smul, product, smul_smul,← ψ.map_add_eq_mul,
    add_neg_cancel, add_neg_cancel, identity, show -a * -b + b * -a = 0 by ring,
    ψ.map_zero_eq_one,one_smul]

theorem unitary (a b : D) : W ψ a b * (W ψ a b)ᴴ = 1 := by
  have h : (W ψ a b)ᴴ = (W ψ a (-b))ᵀ := by
    ext i j
    simp only [conjTranspose_apply,transpose_apply,W,Matrix.of_apply]
    split
    · rw [neg_mul,← conjugate]
      rfl
    · exact star_zero _
  rw [h, inverse]

end Holant.Framework.Weyl
