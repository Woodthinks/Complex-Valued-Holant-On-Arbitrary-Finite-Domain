import Holant.MachineRoutePoweredEmbedding
import Holant.MachineRouteSpectatorTrace
import Holant.ClassicalHilbert

/-! A physical Hilbert slot is a rectangular change of spin basis
on a selected position with a normalized identity spectator. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert

open Matrix Channel ClassicalSum.Cycle Oracle.Chart.Transfer
open scoped Classical Kronecker

variable {A B X : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def insertIdentity : Matrix ((A × B) × (A × B)) (A × A) ℂ :=
  Matrix.of fun i j => if i.1.1 = j.1 ∧ i.2.1 = j.2 ∧ i.1.2 = i.2.2 then 1 else 0

theorem raw_eq_between (U : Matrix X (A × B) ℂ) :
    raw U = between U Uᴴ * insertIdentity := by
  ext ⟨i,j⟩ ⟨a,b⟩
  have h := congrFun (column U (a,b)) (i,j)
  change raw U (i,j) (a,b) = _ at h ⊢
  rw [h]
  change (Slot.action U (Splitting.unit (a,b))) i j = _
  simp only [Slot.action_apply,expand,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.conjTranspose_apply,between,insertIdentity,Matrix.of_apply,Matrix.one_apply,
    Splitting.unit,Matrix.single_apply]
  conv_lhs =>
    enter [2,a',2,t]
    rw [Finset.sum_comm]
  simp [Finset.sum_ite_irrel]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_const_zero,ite_mul,zero_mul]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem between_star (U : Matrix X (A × B) ℂ) : (between U Uᴴ)ᴴ = between Uᴴ U := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change star (U c a * star (U d b)) = star (U c a) * U d b
  rw [star_mul,star_star,mul_comm]

variable [Nonempty B]

theorem normalized_identity_spectator (T : MapOn A ℂ) :
    (factor B • (insertIdentity (A := A) (B := B))) * T *
      (factor B • (insertIdentity (A := A) (B := B)))ᴴ =
      alongside T (ClassicalSum.Cycle.normalized B ℂ) := by
  have hcard : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have scale : factor B * factor B = (Fintype.card B : ℂ)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff_mul_eq hcard).2 (unit (B := B))
  rw [Matrix.conjTranspose_smul,real,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,scale]
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  by_cases hbd : b = d <;> by_cases hfh : f = h <;>
    simp [insertIdentity,alongside,ClassicalSum.Cycle.normalized,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.conjTranspose_apply,ite_and,hbd,hfh,mul_comm,apply_ite]

theorem expand_lift_eq_embedded (U : Matrix X (A × B) ℂ) (T : MapOn A ℂ) :
    expand (lift U) T = embeddedMap U Uᴴ (alongside T (ClassicalSum.Cycle.normalized B ℂ)) := by
  change (factor B • raw U) * T * (factor B • raw U)ᴴ = _
  rw [raw_eq_between,← Matrix.mul_smul,Matrix.conjTranspose_mul,between_star,
    embeddedMap,← normalized_identity_spectator]
  simp only [Matrix.mul_assoc]

end Holant.Pauli.Slot.Hilbert
