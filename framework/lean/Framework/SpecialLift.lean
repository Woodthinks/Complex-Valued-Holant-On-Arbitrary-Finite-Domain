import Framework.SystemBinary
import Framework.Cone
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! Determinant-one lifts of complex projective matrices. Scalar fibres have exactly the root-of-unity ambiguity. In dimension two this reduces to the two signs. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Holant.Framework.Lifts
open Matrix Structure

variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Mat (D : Type) := Matrix D D ℂ
abbrev SL (D : Type) [Fintype D] [DecidableEq D] := Matrix.SpecialLinearGroup D ℂ

theorem unit (A : SL D) : IsUnit (A.val) :=
  (isUnit_iff_isUnit_det _).mpr (by rw [A.property]; exact isUnit_one)

variable [Nonempty D]

theorem normalize (A : Mat D) (u : IsUnit A) :
    ∃ T : SL D, scalarOrbit A=scalarOrbit T.val := by
  have n := ((isUnit_iff_isUnit_det A).mp u).ne_zero
  obtain ⟨c,h⟩ := IsAlgClosed.exists_pow_nat_eq A.det⁻¹ (Fintype.card_pos (α := D))
  have e : c ≠ 0 := by
    intro z
    rw [z,zero_pow Fintype.card_pos.ne'] at h
    exact inv_ne_zero n h.symm
  exact ⟨⟨c • A,by rw [det_smul,h,inv_mul_cancel₀ n]⟩,scalarOrbit_eq_iff.mpr ⟨c,e,rfl⟩⟩

omit [DecidableEq D] in
theorem nonzero {c : ℂ} (h : c^Fintype.card D=1) : c≠0 := by
  rintro rfl
  rw [zero_pow Fintype.card_pos.ne'] at h
  exact zero_ne_one h

theorem fibre (A B : SL D) : scalarOrbit A.val=scalarOrbit B.val ↔
    ∃ c : ℂ, c^Fintype.card D=1 ∧ c • A.val=B.val := by
  rw [scalarOrbit_eq_iff]
  constructor
  · rintro ⟨c,_,t⟩
    have s := congrArg Matrix.det t
    rw [det_smul,A.property,B.property,mul_one] at s
    exact ⟨c,s,t⟩
  rintro ⟨c,h,t⟩
  exact ⟨c,nonzero h,t⟩

theorem signs (d : Fintype.card D=2) (A B : SL D) :
    scalarOrbit A.val=scalarOrbit B.val ↔ A.val=B.val ∨ -A.val=B.val := by
  rw [fibre,d]
  constructor
  · rintro ⟨c,h,t⟩
    rcases sq_eq_one_iff.mp h with rfl|rfl
    · exact .inl (by simpa using t)
    exact .inr (by simpa using t)
  rintro (p|p)
  · exact ⟨1,by simp,by rw [one_smul,p]⟩
  exact ⟨-1,by norm_num,by simpa using p⟩

theorem boolean (d : Fintype.card D=2) (A : Mat D) (u : IsUnit A)
    {z : ℂ} (e : z^2=A.det) (B : SL D) :
    scalarOrbit A=scalarOrbit B.val ↔ z⁻¹ • A=B.val ∨ -(z⁻¹ • A)=B.val := by
  have n := ((isUnit_iff_isUnit_det A).mp u).ne_zero
  have k : z≠0 := by rintro rfl;apply n;rw [← e];norm_num
  let T : SL D := ⟨z⁻¹ • A,by rw [det_smul,d,inv_pow,e,inv_mul_cancel₀ n]⟩
  have p : scalarOrbit A=scalarOrbit T.val := scalarOrbit_eq_iff.mpr ⟨_,inv_ne_zero k,rfl⟩
  rw [p,signs d]

end Holant.Framework.Lifts
