import Holant.ResidueIntrinsicLetter

/-! Integral operators and their inverses in the selected coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.IntrinsicRow
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {X K : Type} [Fintype X] [Nonempty X] [DecidableEq X] [Field K]
  {ν : Place K} {C : Op X} {active : Prop}


namespace Entry
variable (E : Entry ν C active)

def U (a : E.Tag) : Matrix X X ν.A := if h : active then (E.packet h).U a else 1

def V (a : E.Tag) : Matrix X X ν.A := if h : active then (E.packet h).V a else 1

omit [Nonempty X] in
theorem unit : E.U 0 = 1 := by
  by_cases h : active
  · rw [U,dite_eq_left h,(E.packet h).unit]
  rw [U,dite_eq_right h]

omit [Nonempty X] in
theorem reverseUnit : E.V 0 = 1 := by
  by_cases h : active
  · rw [V,dite_eq_left h,(E.packet h).reverseUnit]
  rw [V,dite_eq_right h]

omit [Nonempty X] in
theorem inverse (a : E.Tag) : E.V a * E.U a = 1 := by
  by_cases h : active
  · rw [V,U,dite_eq_left h,dite_eq_left h,(E.packet h).inverse]
  rw [V,U,dite_eq_right h,dite_eq_right h,Matrix.one_mul]

omit [Nonempty X] in
theorem lead (h : active) (a : E.Tag) :
    ∃ c : ℂ,c ≠ 0 ∧ (E.U a).map ν.A.subtype * C = C * (c • (E.basis h).U a) ∧
      (E.V a).map ν.A.subtype * C = C * (c⁻¹ • ((E.basis h).U a)ᴴ) := by
  obtain ⟨c,nz,eq⟩ := (E.packet h).lead a
  have f : (E.U a).map ν.A.subtype * C = C * (c • (E.basis h).U a) := by
    rw [U,dite_eq_left h,eq,Matrix.mul_smul]
  have b : (E.V a).map ν.A.subtype * (E.U a).map ν.A.subtype = 1 := by
    rw [← Matrix.map_mul,E.inverse,Matrix.map_one _ (map_zero _) (map_one _)]
  have g : (c • (E.basis h).U a) * (c⁻¹ • ((E.basis h).U a)ᴴ) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,mul_eq_one_comm.mp ((E.basis h).unit a),
      smul_smul,mul_inv_cancel₀ nz,one_smul]
  refine ⟨c,nz,f,?_⟩
  have e := congrArg (fun M => (E.V a).map ν.A.subtype * M) f
  rw [← Matrix.mul_assoc,b,Matrix.one_mul,← Matrix.mul_assoc] at e
  conv => rhs; lhs; rw [e]
  rw [Matrix.mul_assoc,g,Matrix.mul_one]

theorem legal_U (a : E.Tag) : E.Legal ((E.U a).map ν.reduce) := by
  by_cases h : active
  · obtain ⟨c,_,eq,_⟩ := E.lead h a
    exact ⟨_,_,rfl,eq,fun _ => ⟨a,c,rfl⟩,fun hh => (hh h).elim⟩
  rw [U,dite_eq_right h,Matrix.map_one _ (map_zero _) (map_one _)]
  exact E.one

theorem legal_V (a : E.Tag) : E.Legal ((E.V a).map ν.reduce) := by
  by_cases h : active
  · obtain ⟨c,_,_,eq⟩ := E.lead h a
    obtain ⟨b,d,e⟩ := (E.basis h).adjoint_onLine a
    exact ⟨_,_,rfl,eq,fun _ => ⟨b,c⁻¹*d,by rw [e,smul_smul]⟩,fun hh => (hh h).elim⟩
  rw [V,dite_eq_right h,Matrix.map_one _ (map_zero _) (map_one _)]
  exact E.one

end Entry

end Holant.Pauli.Change.IntrinsicRow
