import Holant.MachineFuseLift
import Holant.ClassicalKron

/-!
# Acting on a subfamily of a common slot chart

Products supported on a chosen subset of slots have identity on the
spectator configuration. In the original space the operators all act
on a common isometric corner.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Change
open scoped Kronecker
variable {X Y Z : Type} [Fintype Y] [Fintype Z]

theorem column_change (e : Y ≃ Z) (V : Matrix X Y ℂ) (A : Op Z) :
    expand (V.submatrix id e.symm) A = expand V (A.submatrix e e) := by
  let B := A.submatrix e e
  have t : A = B.submatrix e.symm e.symm := by
    ext
    simp [B]
  conv_lhs => rw [t]
  rw [expand,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,expand]

variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  (V : Matrix X (Config T) ℂ) (s : Finset I) (M : ∀ i, Op (T i))

theorem one_action (i : I) :
    Slot.action (chart V i) (M i) = expand V (kron (select M {i})) := by
  rw [chart,action_apply,column_change]
  apply congrArg (expand V)
  ext x y
  rw [select_one]
  change _ = if _ then _ else _
  rw [Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply]
  change M i (x i) (y i) * (if (Bundle.view T {i}ᶜ).read x = (Bundle.view T {i}ᶜ).read y then (1 : ℂ) else 0) = _
  split <;> simp

def jointView : Matrix X (Slice T s × Slice T sᶜ) ℂ :=
  V.submatrix id ((Bundle.view T s).split (Bundle.view T sᶜ) rfl).symm

omit [∀ i, Fintype (T i)] in
theorem jointView_iso [Fintype X] (hv : Vᴴ * V = 1) :
    (jointView V s)ᴴ * jointView V s = 1 := by
  rw [jointView,Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,hv,Matrix.submatrix_one_equiv]

theorem all_action :
    Slot.action (jointView V s) (kron (X := fun i : s => T i) (Y := fun i : s => T i)
      (fun i => M i)) = expand V (kron (select M s)) := by
  rw [jointView,action_apply,column_change]
  apply congrArg (expand V)
  ext x y
  rw [Matrix.submatrix_apply,Matrix.kronecker_apply]
  let other := fun i : ↥(sᶜ) => T i
  have e : (1 : Op (Slice T sᶜ)) = kron (X := other) (Y := other) (fun i => 1) :=
    (kron_one (X := other)).symm
  rw [e]
  have q := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)
    (fun i => select M s i (x i) (y i))
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ s)) (Finset.Subtype.fintype s)] at q
  refine Eq.trans ?_ q
  congr 1
  · change (∏ i : s, M i.val (x i.val) (y i.val)) = _
    refine Fintype.prod_equiv (Equiv.subtypeEquiv (Equiv.refl I)
      (p := fun i => i ∈ s) (q := fun i => i ∈ s) (fun _ => Iff.rfl))
      (fun i => M i.val (x i.val) (y i.val))
      (fun i => select M s i.val (x i.val) (y i.val)) ?_
    intro i
    change M i.val (x i.val) (y i.val) = select M s i.val (x i.val) (y i.val)
    simp [select,i.property]
  · change (∏ i : ↥(sᶜ), (1 : Op (T i)) (x i) (y i)) = _
    exact Fintype.prod_equiv (Equiv.subtypeEquiv (Equiv.refl I)
      (p := fun i => i ∈ sᶜ) (q := fun i => i ∉ s) (fun _ => Finset.mem_compl)) _ _
      (fun i => by
        change _ = select M s i.val (x i.val) (y i.val)
        simp [select,Finset.mem_compl.mp i.property])

end Holant.Pauli.Slot.Hilbert
