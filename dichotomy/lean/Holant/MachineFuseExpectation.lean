import Holant.MachineFuseMarginal
import Holant.ClassicalSpreadRead

/-!
# One- and two-position expectations in a physical chart
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Change
open scoped Kronecker
variable {X I A : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {V : Matrix X (Config T) ℂ} {s : Finset I} [Fintype A] [DecidableEq A]

def face (V : Matrix X (Config T) ℂ) (F : Bundle T s A) :=
  V.submatrix id (F.split (Bundle.view T sᶜ) rfl).symm

omit [∀ i, Fintype (T i)] [Fintype A] in
theorem face_iso (hv : Vᴴ * V = 1) (F : Bundle T s A) :
    (face V F)ᴴ * face V F = 1 := by
  rw [face,Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    hv,Matrix.submatrix_one_equiv]

theorem expectation (f : Config T → ℂ) (hv : Vᴴ * V = 1) (F : Bundle T s A) (M : Op A) :
    trace (expand V (vecMulVec f (star f)) * Slot.action (face V F) M) =
      trace (reduced f F * M) := by
  let e := F.split (Bundle.view T sᶜ) rfl
  let g := f ∘ e.symm
  have he : expand (face V F) (vecMulVec g (star g)) = expand V (vecMulVec f (star f)) := by
    rw [face,column_change]
    apply congrArg (expand V)
    ext
    simp [Matrix.vecMulVec_apply,g,e]
  have hu := face_iso hv F
  have hf : left (vecMulVec g (star g)) = reduced f F := by
    ext x y
    rw [reduced_entry f F (Bundle.view T sᶜ) rfl]
    rfl
  rw [← he,action_apply,expand_mul hu,expand_trace hu,tested_left,hf]

variable {i j : I} (h : i ≠ j)

omit [Fintype X] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
include h in
theorem other_iff (x y : Config T) :
    (Bundle.view T {i}ᶜ).read x = (Bundle.view T {i}ᶜ).read y ↔
      x j = y j ∧ (Bundle.view T ({i,j}ᶜ)).read x = (Bundle.view T ({i,j}ᶜ)).read y := by
  rw [(Bundle.view T _).eq,(Bundle.view T _).eq]
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨fun H => ⟨H j h.symm, fun k hk => H k hk.1⟩,fun H k hk =>
    if e : k = j then by subst k; exact H.1 else H.2 k ⟨hk,e⟩⟩

omit [Fintype X] in
theorem first_on_face (V : Matrix X (Config T) ℂ) (M : Op (T i)) :
    Slot.action (chart V i) M =
      Slot.action (face V ((Bundle.one T j).add i (by simp [h]))) (M ⊗ₖ 1) := by
  rw [action_apply,action_apply,chart,face,column_change,column_change]
  apply congrArg (expand V)
  ext x y
  simp only [Matrix.submatrix_apply]
  change M (x i) (y i) * (if (Bundle.view T {i}ᶜ).read x = (Bundle.view T {i}ᶜ).read y then _ else _) =
    M (x i) (y i) * (if x j = y j then _ else _) * (if (Bundle.view T ({i,j}ᶜ)).read x = (Bundle.view T ({i,j}ᶜ)).read y then _ else _)
  simp only [other_iff h x y,ite_and]
  split_ifs <;> simp_all

omit [Fintype X] in
theorem second_on_face (V : Matrix X (Config T) ℂ) (N : Op (T j)) :
    Slot.action (chart V j) N =
      Slot.action (face V ((Bundle.one T j).add i (by simp [h]))) (1 ⊗ₖ N) := by
  rw [action_apply,action_apply,chart,face,column_change,column_change]
  apply congrArg (expand V)
  ext x y
  simp only [Matrix.submatrix_apply]
  change N (x j) (y j) * (if (Bundle.view T {j}ᶜ).read x = (Bundle.view T {j}ᶜ).read y then _ else _) =
    (if x i = y i then _ else _) * N (x j) (y j) * (if (Bundle.view T ({i,j}ᶜ)).read x = (Bundle.view T ({i,j}ᶜ)).read y then _ else _)
  have he := other_iff h.symm x y
  rw [Finset.pair_comm j i] at he
  simp only [he,ite_and]
  split_ifs <;> simp_all

theorem two_seen (f : Config T → ℂ) (hv : Vᴴ * V = 1) (M : Op (T i)) (N : Op (T j)) :
    trace (Slot.action (chart V j) N *
      (expand V (vecMulVec f (star f)) * Slot.action (chart V i) M)) =
    trace (reduced f ((Bundle.one T j).add i (by simp [h])) * (M ⊗ₖ N)) := by
  rw [Matrix.trace_mul_comm,Matrix.mul_assoc,first_on_face h,second_on_face h,
    action_mul (face_iso hv _),← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,expectation f hv]

end Holant.Pauli.Slot.Hilbert
