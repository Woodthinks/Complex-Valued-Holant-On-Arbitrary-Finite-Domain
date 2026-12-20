import Holant.ScalarCoverTileOperator
import Holant.ClassicalToralShift

/-! The identities on the unused axes permit removal of every pure
pair simultaneously, with the same eigenvalue in each nonzero slice. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Matrix Oracle.Chart Bundle
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  [Field K] (s : Finset I) (M : ∀ i,Matrix (D i) (D i) K)

omit [∀ i,Fintype (D i)] in
theorem identity_complement
    (idle : ∀ i,i ∉ s → M i = 1) (x y : Config D) :
    let e := (view D s).split (view D sᶜ) rfl
    Weyl.kron M x y = Weyl.kron (fun i : s => M i.val) (e x).1 (e y).1 *
      (if (e x).2 = (e y).2 then 1 else 0) := by
  let g (i : I) := M i (x i) (y i)
  let e := (view D s).split (view D sᶜ) rfl
  have expand : (∏ i,g i) = (∏ i : s,g i) * ∏ i : (sᶜ : Finset I),g i := by
    rw [Finset.prod_coe_sort,Finset.prod_coe_sort,Finset.prod_mul_prod_compl]
  refine expand.trans (congrArg ((∏ i : s,g i) * ·) ?_)
  by_cases he : (e x).2 = (e y).2
  · rw [ite_eq_left he]
    refine Finset.prod_eq_one fun i _ => ?_
    have eq : x i = y i := congrFun he i
    simp only [g,idle _ (Finset.mem_compl.mp i.property),Matrix.one_apply,ite_eq_left eq]
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have ne : x i ≠ y i := hi
    simp only [g,idle _ (Finset.mem_compl.mp i.property),Matrix.one_apply,ite_eq_right ne]

theorem retain_eigenvalue
    (idle : ∀ i,i ∉ s → M i = 1)
    (f : Config D → K) (reg : Slice D s → K) (rest : Slice D sᶜ → K)
    (factor : ∀ x,f x = reg ((view D s).read x) * rest ((view D sᶜ).read x))
    (nz : f ≠ 0) (c : K) :
    Weyl.kron M *ᵥ f = c • f ↔
      Weyl.kron (fun i : s => M i.val) *ᵥ reg = c • reg := by
  let e := (view D s).split (view D sᶜ) rfl
  let N := Weyl.kron (fun i : s => M i.val)
  have F (x) : f x = reg (e x).1 * rest (e x).2 := factor x
  have read (x) : (Weyl.kron M *ᵥ f) x = (N *ᵥ reg) (e x).1 * rest (e x).2 := by
    rw [Matrix.mulVec,dotProduct,← e.symm.sum_comp,Fintype.sum_prod_type,
      Matrix.mulVec,dotProduct,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [identity_complement s M idle,F,e,Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single_of_mem ((e x).2) (Finset.mem_univ _)]
    · change N (e x).1 a * (if (e x).2 = (e x).2 then (1 : K) else 0) *
          (reg a * rest (e x).2) = _
      rw [ite_eq_left rfl,mul_one,mul_assoc]
    · intro b _ ne
      change N (e x).1 a * (if (e x).2 = b then (1 : K) else 0) * (reg a * rest b) = 0
      rw [ite_eq_right (Ne.symm ne),mul_zero,zero_mul]
  constructor
  · intro eq
    obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
    have nz' : rest (e x).2 ≠ 0 := right_ne_zero_of_mul ((F x).symm.trans_ne hx)
    funext a
    have hit := congrFun eq (e.symm (a,(e x).2))
    rw [read,Pi.smul_apply,F,Equiv.apply_symm_apply] at hit
    exact mul_right_cancel₀ nz' (hit.trans (mul_assoc _ _ _).symm)
  · intro eq
    funext x
    rw [read,show N *ᵥ reg = _ from eq,Pi.smul_apply,Pi.smul_apply,F]
    exact mul_assoc _ _ _

end Holant.Pauli.Change.Ready.Retained
