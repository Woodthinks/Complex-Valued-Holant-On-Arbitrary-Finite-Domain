import Framework.ReachedQuotient

/-! A four-term identity for a general, possibly degenerate, reachable space. The two oriented radical terms are adjoints of one another. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Reached
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D]
variable {W : Submodule ℂ (D → ℂ)} {n : ℕ} (u : Frame W n)

def Frame.core := u.H*u.Hᵀ
def Frame.rad := u.A-u.core*u.A
def Frame.dark := 1-u.core-u.rad-u.radᵀ

omit [DecidableEq D] in
theorem Frame.core_symm : u.coreᵀ=u.core := by rw [core,transpose_mul,transpose_transpose]

omit [DecidableEq D] in
theorem Frame.core_idem : u.core*u.core=u.core := by
  unfold core
  rw [← Matrix.mul_assoc,Matrix.mul_assoc u.H u.Hᵀ u.H,u.orth,Matrix.mul_one]

omit [DecidableEq D] in
theorem Frame.core_in : u.A*u.core=u.core := by rw [core,← Matrix.mul_assoc,u.inside]

omit [DecidableEq D] in
theorem Frame.rad_in : u.A*u.rad=u.rad := by
  rw [rad,Matrix.mul_sub,u.idem,← Matrix.mul_assoc,u.core_in]

omit [DecidableEq D] in
theorem Frame.rad_out : u.radᵀ*u.A=0 := by
  rw [rad,transpose_sub,transpose_mul,u.core_symm,Matrix.sub_mul,core,u.capture,sub_self]

theorem Frame.dark_symm : u.darkᵀ=u.dark := by
  rw [dark,transpose_sub,transpose_sub,transpose_sub,transpose_one,u.core_symm,transpose_transpose,
    sub_right_comm]

theorem Frame.dark_out : u.dark*u.A=0 := by
  have t : u.rad*u.A=u.rad := by rw [rad,Matrix.sub_mul,u.idem,Matrix.mul_assoc,u.idem]
  rw [dark,Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,t,u.rad_out,sub_zero]
  exact sub_self _

theorem Frame.resolve : u.core+u.dark+u.rad+u.radᵀ=1 := by
  unfold dark
  abel

end Holant.Framework.Reached
