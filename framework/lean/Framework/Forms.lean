import Framework.RootMatrix

/-! Symmetric bilinear forms and their transpose adjoints. Invertibility is tested over the complex numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Forms
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Mat (D : Type) := Matrix D D ℂ

structure Metric (C : Mat D) : Prop where
  symm : Cᵀ=C
  unit : IsUnit C

def adj (C X : Mat D) := C⁻¹*Xᵀ*C
def pull (C A : Mat D) := Aᵀ*C*A
def gram (A : Mat D) := Aᵀ*A

variable {B C A X Y : Mat D}

theorem inv (h : IsUnit A) : A⁻¹*A=1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)

theorem right (h : IsUnit A) : A*A⁻¹=1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)

theorem tr (h : IsUnit A) : IsUnit Aᵀ := (isUnit_transpose _).mpr h

theorem standard : Metric (1 : Mat D) := ⟨transpose_one,isUnit_one⟩

theorem basis (u : IsUnit A) : Metric (gram A) :=
  ⟨by rw [gram,transpose_mul,transpose_transpose],(tr u).mul u⟩

namespace Metric
variable (h : Metric C)
include h

theorem transported (u : IsUnit A) : Metric (pull C A) :=
  ⟨by rw [pull,transpose_mul,transpose_mul,h.symm,transpose_transpose,Matrix.mul_assoc],
    ((tr u).mul h.unit).mul u⟩

theorem realize : ∃ A : Mat D, IsUnit A ∧ gram A=C := by
  obtain ⟨T,t,k⟩ := Rank.unit_symmetric h.symm h.unit
  exact ⟨Tᵀ,tr k,by rw [gram,transpose_transpose,t]⟩

theorem rule (X : Mat D) : C * adj C X=Xᵀ*C := by
  rw [adj,← Matrix.mul_assoc,← Matrix.mul_assoc,right h.unit,Matrix.one_mul]

theorem equation : adj C X=Y ↔ Xᵀ*C=C*Y := by
  rw [← h.rule X]
  exact ⟨fun t => by rw [t],h.unit.mul_left_cancel⟩

theorem reverse (X Y : Mat D) : adj C (X*Y)=adj C Y*adj C X := by
  apply h.equation.mpr
  rw [transpose_mul,← Matrix.mul_assoc C,h.rule,Matrix.mul_assoc,Matrix.mul_assoc,h.rule]

theorem self (X : Mat D) : (adj C X)ᵀ*C=C*X := by
  have a := congrArg Matrix.transpose (h.rule X)
  rwa [transpose_mul,transpose_mul,transpose_transpose,h.symm] at a

theorem twice (X : Mat D) : adj C (adj C X)=X := h.equation.mpr (h.self X)

theorem scalar (x : ℂ) : adj C (x • 1)=x • 1 := by
  rw [h.equation,transpose_smul,transpose_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one]

end Metric

end Holant.Framework.Forms
