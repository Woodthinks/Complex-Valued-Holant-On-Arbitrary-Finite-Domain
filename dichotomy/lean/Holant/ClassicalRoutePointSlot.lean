import Holant.ClassicalRoutePureBridge
import Holant.MachineRouteJointSlotVisits

/-! Physical point embeddings are rectangular route slot lifts; their
pure physical bridge uses the normalized paired coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Oracle.Transfer Oracle.Chart.Transfer Slot.Toral
open scoped Classical ComplexOrder MatrixOrder

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

/-- The actual physical embedding and its adjoint form the same slot
lift used in the native bridge construction. -/
def pointSlot (x : W.Point) : SlotLift (W.pointSpace x) (SpaceAt x) where
  U := W.pointLift x
  V := (W.pointLift x)ᴴ
  project := by
    change W.pointLift x * (W.pointLift x)ᴴ = _
    rfl
  inverse := by
    refine (W.pointLift_iso x).trans ?_
    ext i j
    by_cases same : i = j <;> simp [Matrix.one_apply,same]

theorem adjointAction_between {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) :
    between ((normFactor M)⁻¹ • M) Mᴴ = adjointAction M := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [between,adjointAction,Channel.paired,
    Matrix.conjTranspose_apply,Matrix.transpose_apply]
  ring

/-- The normalized physical bond and its adjoint are mutual inverses. -/
theorem normalized_bond_inverse {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) (unit : Proportional M) :
    ((normFactor M)⁻¹ • M) * Mᴴ = 1 ∧
      Mᴴ * ((normFactor M)⁻¹ • M) = 1 := by
  rcases isEmpty_or_nonempty A with empty | inhabited
  · have z : M = 0 := Matrix.ext fun i _ => (isEmptyElim i)
    obtain ⟨c,hc,_,right⟩ := unit
    rw [z,Matrix.mul_zero] at right
    have one : (1 : Matrix B B ℂ) = 0 :=
      (smul_eq_zero.mp right.symm).resolve_left hc.ne'
    refine ⟨Matrix.ext fun i _ => isEmptyElim i,?_⟩
    rw [z,smul_zero,Matrix.mul_zero,one]
  have h : normFactor M ≠ 0 := unit.factor.1.ne'
  constructor
  · rw [Matrix.smul_mul,unit.factor.2.1,smul_smul,inv_mul_cancel₀ h,one_smul]
  · rw [Matrix.mul_smul,unit.factor.2.2,smul_smul,inv_mul_cancel₀ h,one_smul]

omit [DecidableEq D] in
/-- The physical connector is precisely a slot bridge of the normalized
pair and its reciprocal. -/
theorem embedded_as_pointSlot_bridge {x y : W.Point}
    (M : Matrix (SpaceAt x) (SpaceAt y) ℂ) :
    W.embedded M = (W.pointSlot x).bridge (W.pointSlot y)
      ((normFactor M)⁻¹ • M) Mᴴ := by
  rw [SlotLift.bridge,adjointAction_between]
  rfl

omit [DecidableEq D] in
/-- The reverse bridge is the adjoint of a proportional connector. -/
theorem embedded_adjoint_as_pointSlot_bridge {x y : W.Point}
    (M : Matrix (SpaceAt x) (SpaceAt y) ℂ) (unit : Proportional M) :
    (W.embedded M)ᴴ = (W.pointSlot y).bridge (W.pointSlot x)
      Mᴴ ((normFactor M)⁻¹ • M) := by
  have scalar : star (normFactor M) = normFactor M :=
    (IsSelfAdjoint.of_nonneg unit.factor.1.le).star_eq
  rw [embedded,SlotLift.bridge,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,unit.action_star]
  have middle : adjointAction Mᴴ = between Mᴴ ((normFactor M)⁻¹ • M) := by
    rw [← unit.action_star,← adjointAction_between]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [between,Matrix.conjTranspose_apply,star_inv₀,scalar]
    ring
  rw [middle,Matrix.mul_assoc]
  rfl

end Holant.Pauli.Sites.Selection
