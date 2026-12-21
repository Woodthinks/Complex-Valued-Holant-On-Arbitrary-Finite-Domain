import Framework.FiniteLift

/-! The determinant-one group modulo scalar roots of unity is the one-wire projective action. The realization is compatible with reversal and respects inclusion of lists. -/
set_option autoImplicit false
set_option maxHeartbeats 936000
noncomputable section
namespace Holant.Framework.Lifts
open Matrix Structure

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable (S : Systems.Projective D) (p : (Rows.directions S.val).Finite)

def matrix : group S p →* Mat D := Matrix.SpecialLinearGroup.coeMonoidHom.comp (group S p).subtype

def action : group S p →* (Mat (D × D))ˣ :=
  (Projective.action.comp (matrix S p)).toHomUnits

theorem forget (A : group S p) :
    (action S p A).val=Projective.action (matrix S p A) := rfl

theorem kernel : (action S p).ker=(Subgroup.center (SL D)).comap (group S p).subtype := by
  ext A
  rw [MonoidHom.mem_ker,Units.ext_iff,forget,Units.val_one,Projective.action_eq_one_iff]
  change (∃ c : ℂ, c ≠ 0 ∧ A.val.val=c • 1) ↔ A.val ∈ Subgroup.center (SL D)
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨c,_,e⟩
    have t := congrArg Matrix.det e
    rw [A.val.property,det_smul,det_one,mul_one] at t
    exact ⟨c,t.symm,by rw [e,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]⟩
  rintro ⟨c,t,e⟩
  exact ⟨c,nonzero t,by rw [← e,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]⟩

abbrev scalars := (Subgroup.center (SL D)).comap (group S p).subtype

def quotient : (group S p ⧸ scalars S p) ≃* (action S p).range :=
  (QuotientGroup.quotientMulEquivOfEq (kernel S p).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

theorem eq_iff (A B : group S p) : action S p A=action S p B ↔
    scalarOrbit A.val.val=scalarOrbit B.val.val := by
  rw [Units.ext_iff,forget,forget]
  exact Projective.action_eq_iff (unit A.val)

theorem image :
    Units.val '' ((action S p).range : Set (Mat (D × D))ˣ)=
    Projective.action '' (Rows.units S.val : Set (Mat D)) := by
  ext M
  constructor
  · rintro ⟨_,⟨A,rfl⟩,rfl⟩
    exact ⟨A.val.val,⟨A.property,unit _⟩,rfl⟩
  rintro ⟨X,⟨m,u⟩,rfl⟩
  have k : scalarOrbit X ∈ Rows.directions S.val := ⟨X,⟨m,u⟩,rfl⟩
  rw [← all_directions] at k
  obtain ⟨A,a,e⟩ := k
  exact ⟨_,⟨⟨A,a⟩,rfl⟩,(Projective.action_eq_iff (unit A)).mpr e⟩

def reversal (A : group S p) : group S p := ⟨A.val.transpose,transpose S _ A.property⟩

theorem reverse (A : group S p) :
    (action S p (reversal S p A)).val=(action S p A).valᵀ := by
  change Projective.action A.val.valᵀ=(Projective.action A.val.val)ᵀ
  simp only [Projective.action,MonoidHom.coe_mk,OneHom.coe_mk,← transpose_nonsing_inv]
  rfl

end Holant.Framework.Lifts
