import Holant.MachineTerminalJointFrame
import Holant.MachineWiringScalar

/-! Assembling a common change of basis on a register wire.
The two incidence charts act on matrices by conjugation. Their
matrix actions determine the underlying wire change up to a scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {K A : Type} [Field K] [Fintype A] [DecidableEq A]

theorem stack_projective_left (U V X Y : Matrix A A K)
    (uv : U * V = 1) (_xy : X * Y = 1) (same : stack U V = stack X Y) :
    ∃ t : Kˣ,U = t.val • X := by
  cases isEmpty_or_nonempty A with
  | inl empty =>
    exact ⟨1,Subsingleton.elim _ _⟩
  | inr active =>
    have nv : V ≠ 0 := fun z => zero_ne_one ((Matrix.mul_zero U).symm.trans
      (by simpa only [z] using uv))
    have nu : U ≠ 0 := fun z => zero_ne_one ((Matrix.zero_mul V).symm.trans
      (by simpa only [z] using uv))
    obtain ⟨i,j,h⟩ : ∃ i j,V i j ≠ 0 := by
      by_contra! zero
      exact nv (Matrix.ext zero)
    have proportional : U = (Y i j / V i j) • X := by
      ext a b
      change U a b = Y i j / V i j * X a b
      apply mul_right_cancel₀ h
      have read : U a b * V i j = X a b * Y i j :=
        congrArg (fun M : Matrix (A × A) (A × A) K => M (a,j) (b,i)) same
      rw [read,mul_comm (Y i j / V i j),mul_assoc,div_mul_cancel₀ _ h]
    have nonzero : Y i j / V i j ≠ 0 := by
      intro zero
      rw [zero,zero_smul] at proportional
      exact nu proportional
    exact ⟨Units.mk0 _ nonzero,proportional⟩

theorem stack_projective_right (U V X Y : Matrix A A K)
    (uv : U * V = 1) (xy : X * Y = 1) (same : stack U V = stack X Y) :
    ∃ t : Kˣ,V = t.val • Y := by
  obtain ⟨t,h⟩ := stack_projective_left U V X Y uv xy same
  refine ⟨t⁻¹,?_⟩
  calc
    V = Y * (X * V) := by rw [← Matrix.mul_assoc,mul_eq_one_comm.mp xy,Matrix.one_mul]
    _ = (t⁻¹).val • Y := by
      rw [h,Matrix.smul_mul] at uv
      have eq : X * V = t.inv • (1 : Matrix A A K) := by
        rw [← uv,smul_smul,t.inv_val,one_smul]
      rw [eq,Matrix.mul_smul,Matrix.mul_one]
      rfl

end Holant.Oracle.Chart.JointFrame

namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical
attribute [local instance] portFinite portDecidable

variable {v n : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D : Fin n → Type} {K : Type} [Field K]
  [∀ e,Fintype (D e)] [∀ e,DecidableEq (D e)]

abbrev PortChanges (K : Type) {v n : ℕ} {r : Fin v → ℕ}
    (p : Wiring r n) (D : Fin n → Type) :=
  ∀ v,∀ i,Matrix (Port p D v i) (Port p D v i) K

def slotActionAt (H L : PortChanges K p D) (a : Fin v) (i : Fin (r a)) :=
  if (p ⟨a,i⟩).2 then stack (L a i)ᵀ (H a i)ᵀ else stack (H a i) (L a i)

def globalAction (H L : PortChanges K p D) : Prop :=
  ∃ S : ∀ e,Matrix (D e × D e) (D e × D e) K,
    ∀ a i,slotActionAt p H L a i = S (p ⟨a,i⟩).1

theorem slot_scalars (H L : PortChanges K p D)
    (undo : ∀ a i,H a i * L a i = 1) (coherent : globalAction p H L) :
    ∃ U V : ∀ e,Matrix (D e) (D e) K,
      (∀ e,U e * V e = 1) ∧ ∀ a i,∃ t : Kˣ,H a i = t.val • into p U V a i := by
  obtain ⟨S,view⟩ := coherent
  have edge (e : Fin n) : ∃ U V : Matrix (D e) (D e) K,
      U * V = 1 ∧ stack V U = S e := by
    obtain ⟨⟨a,i⟩,matchEnd⟩ := p.surjective ⟨e,false⟩
    have place : (p ⟨a,i⟩).1 = e := congrArg Sigma.fst matchEnd
    subst e
    have side : (p ⟨a,i⟩).2 = false := congrArg (fun z : Σ _ : Fin n,Bool => z.2) matchEnd
    refine ⟨L a i,H a i,mul_eq_one_comm.mp (undo a i),?_⟩
    simpa only [slotActionAt,side,Bool.false_eq_true,ite_false] using view a i
  choose U V uv read using edge
  refine ⟨U,V,uv,fun a i => ?_⟩
  have eq := (view a i).trans (read _).symm
  unfold slotActionAt at eq
  by_cases side : (p ⟨a,i⟩).2 = true
  · rw [ite_eq_left side] at eq
    obtain ⟨t,h⟩ := stack_projective_right _ _ _ _
      (by rw [← Matrix.transpose_mul,undo,Matrix.transpose_one]) (mul_eq_one_comm.mp (uv _)) eq
    refine ⟨t,?_⟩
    have transpose := congrArg Matrix.transpose h
    rw [Matrix.transpose_transpose,Matrix.transpose_smul] at transpose
    simpa only [into,side,ite_true] using transpose
  · rw [ite_eq_right side] at eq
    obtain ⟨t,h⟩ := stack_projective_left _ _ _ _ (undo a i) (mul_eq_one_comm.mp (uv _)) eq
    exact ⟨t,by simpa only [into,side,Bool.false_eq_true,ite_false] using h⟩

theorem contraction_global (H L : PortChanges K p D)
    (undo : ∀ a i,H a i * L a i = 1) (coherent : globalAction p H L)
    (f : ∀ a,State p D a → K) (s : Fin v → K) (nz : ∀ a,s a ≠ 0) :
    eval p (fun a => s a • (kron (H a) *ᵥ f a)) ≠ 0 ↔ eval p f ≠ 0 := by
  obtain ⟨U,V,uv,rc⟩ := slot_scalars p H L undo coherent
  choose t move using rc
  let w (a : Fin v) := s a * ∏ i,(t a i).val
  have live : (∏ a,w a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ =>
    mul_ne_zero (nz a) (Finset.prod_ne_zero_iff.mpr fun i _ => (t a i).ne_zero)
  have eq (a : Fin v) : s a • (kron (H a) *ᵥ f a) = w a • transform p U V f a := by
    have matrix : kron (H a) = (∏ i,(t a i).val) • kron (into p U V a) := by
      ext i j
      change (∏ u,H a u (i u) (j u)) = (∏ u,(t a u).val) * ∏ u,into p U V a u (i u) (j u)
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun u _ => congrFun (congrFun (move a u) (i u)) (j u))
    rw [matrix,Matrix.smul_mulVec,smul_smul]
    rfl
  rw [funext eq,reference,contraction p U V uv,mul_ne_zero_iff]
  exact ⟨And.right,fun h => ⟨live,h⟩⟩

end Holant.Quadratic.Mixed.WeylNetwork
