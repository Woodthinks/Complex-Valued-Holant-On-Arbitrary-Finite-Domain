import Holant.MachineTerminalStandardAlgebra
import Holant.ClassicalLiftBlock

/-! A complex terminal slot is the standard trace projector transported
through its rectangular isometric position frame. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical Kronecker

variable {D A B : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty B]

theorem standard_algebra :
    AlgebraProjection (standardProjector (A:=A) (B:=B) (K:=ℂ)) := by
  have live : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let E := standardProjector (A:=A) (B:=B) (K:=ℂ)
  have image (X : Matrix (A × B) (A × B) ℂ) :
      ∃ Z : Matrix A A ℂ, project E X = Z ⊗ₖ (1 : Matrix B B ℂ) := by
    refine ⟨fun a c => (Fintype.card B : ℂ)⁻¹ * ∑ t : B,X (a,t) (c,t),?_⟩
    ext ⟨a,b⟩ ⟨c,d⟩
    change project E X (a,b) (c,d) = ((Fintype.card B : ℂ)⁻¹ * ∑ t : B,X (a,t) (c,t)) * (1 : Matrix B B ℂ) b d
    simp [E,standard_project,Matrix.one_apply]
  have fixed (Z : Matrix A A ℂ) :
      project E (Z ⊗ₖ (1 : Matrix B B ℂ)) = Z ⊗ₖ (1 : Matrix B B ℂ) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [E,standard_project,Matrix.one_apply,live]
  constructor
  · intro X
    obtain ⟨Z,e⟩ := image X
    change project E (project E X) = project E X
    rw [e,fixed]
  · simpa only [Matrix.one_kronecker_one] using fixed 1
  · intro X Y hx hy
    obtain ⟨R,hr⟩ := image X
    obtain ⟨S,hs⟩ := image Y
    have hx' := hx.symm.trans hr
    have hy' := hy.symm.trans hs
    rw [hx',hy',← Matrix.mul_kronecker_mul,Matrix.one_mul]
    exact fixed _
  · apply project_trace_of_flip
    intro x y
    simp [standardProjector,eq_comm,and_left_comm,and_comm]

omit [Nonempty B] [Fintype D] [DecidableEq D] in
private theorem raw_standard (U : Matrix D (A × B) ℂ) :
    raw U = stack U Uᴴ * binaryEmbedding ℂ := by
  ext ⟨x,y⟩ ⟨a,b⟩
  have col := congrFun (column U (a,b)) (x,y)
  change raw U (x,y) (a,b) =
    flat (U * ((Splitting.unit (a,b)) ⊗ₖ (1 : Matrix B B ℂ)) * Uᴴ) (x,y) at col
  rw [col,flat_stack]
  have e : flat ((Splitting.unit (a,b)) ⊗ₖ (1 : Matrix B B ℂ)) =
      (binaryEmbedding (E:=B) ℂ).col (a,b) := by
    funext ⟨⟨i,t⟩,⟨j,u⟩⟩
    simp [flat,Splitting.unit,Matrix.single_apply,Matrix.one_apply,
      binaryEmbedding,Matrix.col,ite_and,eq_comm]
    split_ifs <;> rfl
  rw [e]
  rfl

omit [Nonempty B] [Fintype D] [DecidableEq D] in
theorem raw_entry (U : Matrix D (A × B) ℂ) (x y : D) (a b : A) :
    raw U (x,y) (a,b) = ∑ t : B,U x (a,t) * star (U y (b,t)) := by
  rw [raw_standard,Matrix.mul_apply]
  simp [stack,binaryEmbedding,Fintype.sum_prod_type,ite_and]

omit [Nonempty B] in
private theorem standard_binary :
    standardProjector (A:=A) (B:=B) (K:=ℂ) =
      (Fintype.card B : ℂ)⁻¹ •
        ((binaryEmbedding (B:=A) (E:=B) ℂ) * (binaryEmbedding ℂ)ᴴ) := by
  ext x y
  simp only [standardProjector,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,binaryEmbedding]
  rw [Fintype.sum_eq_single (x.1.1,x.2.1)]
  · split_ifs <;> simp_all only [star_one,star_zero,mul_one,mul_zero] <;> grind
  · intro p hp
    have no : ¬ ((x.1.1,x.2.1) = p ∧ x.1.2 = x.2.2) := fun h => hp h.1.symm
    exact mul_eq_zero_of_left (ite_eq_right no) _

omit [Fintype D] [DecidableEq D] in
theorem space_standard (U : Matrix D (A × B) ℂ) :
    space U = stack U Uᴴ * (standardProjector (A:=A) (B:=B) (K:=ℂ)) * stack Uᴴ U := by
  have hB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have factor_sq : factor B * factor B = (Fintype.card B : ℂ)⁻¹ := by
    apply mul_right_cancel₀ hB
    rw [unit,inv_mul_cancel₀ hB]
  have rev : (stack U Uᴴ)ᴴ = stack Uᴴ U := by
    ext ⟨⟨i,t⟩,⟨j,u⟩⟩ ⟨x,y⟩
    simp [stack]
  rw [space,lift,Matrix.conjTranspose_smul,real,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,factor_sq,raw_standard,Matrix.conjTranspose_mul,rev,standard_binary]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem space_casimir (U : Matrix D (A × B) ℂ) (isometry : Uᴴ * U = 1) :
    CasimirIdentity (space U) (U * Uᴴ) (Fintype.card B) := by
  rw [space_standard]
  exact (standard_casimir_identity (A:=A) (B:=B)
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).frame U Uᴴ isometry

theorem space_rank (U : Matrix D (A × B) ℂ) (isometry : Uᴴ * U = 1) :
    (space U).rank = Fintype.card A ^ 2 := by
  have t : ((space U).rank : ℂ) = (Fintype.card A ^ 2 : ℕ) := by
    rw [← Oracle.Chart.idempotent_trace _ (projection isometry),space,
      Matrix.trace_mul_comm,iso isometry,Matrix.trace_one,Fintype.card_prod,pow_two]
  exact_mod_cast t

theorem space_corner (U : Matrix D (A × B) ℂ) (isometry : Uᴴ * U = 1) :
    CornerProjection (space U) (U * Uᴴ) := by
  rw [space_standard]
  exact (standard_algebra (A:=A) (B:=B)).frame U Uᴴ isometry

end Holant.Pauli.Slot.Hilbert
