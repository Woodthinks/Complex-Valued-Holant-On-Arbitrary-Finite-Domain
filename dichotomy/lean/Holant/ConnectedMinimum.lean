import Holant.ConnectedTensor
import Holant.Whole

/-! A minimum of each component gives a minimum for the whole cut.
The action splits exactly along the colours, including when either
component has no colours. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Gauge Invariant

section Cut
variable {C A B D : Type} (e : C ≃ A ⊕ B)

private def cutWords : (C → D) ≃ (A → D) × (B → D) where
  toFun x := (fun a => x (e.symm (.inl a)),fun b => x (e.symm (.inr b)))
  invFun y := fun c => Sum.elim y.1 y.2 (e c)
  left_inv x := by
    funext c
    obtain ⟨t,rfl⟩ := e.symm.surjective c
    cases t <;> simp
  right_inv y := by
    rcases y with ⟨u,v⟩
    simp

variable [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D]

private theorem sum_cut {R : Type} [CommSemiring R] (f : (A → D) → R) (g : (B → D) → R) :
    (∑ z : C → D,f (fun a => z (e.symm (.inl a))) * g (fun b => z (e.symm (.inr b)))) =
      (∑ x,f x) * ∑ y,g y := by
  calc
    _ = ∑ p : (A → D) × (B → D),f p.1 * g p.2 :=
      Fintype.sum_equiv (cutWords e) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem normSq_cutTensor (U : Op A D) (V : Op B D) :
    normSq (cutTensor e U V) = normSq U * normSq V := by
  simp only [normSq,cutTensor,of_apply,Complex.normSq_mul]
  refine Eq.trans ?_ (sum_cut e (fun x => ∑ y,Complex.normSq (U x y))
    (fun x => ∑ y,Complex.normSq (V x y)))
  exact Finset.sum_congr rfl fun x _ =>
    sum_cut e (fun y => Complex.normSq (U (fun a => x (e.symm (.inl a))) y))
      (fun y => Complex.normSq (V (fun b => x (e.symm (.inr b))) y))

private theorem cutTensor_mul (U U' : Op A D) (V V' : Op B D) :
    cutTensor e U V * cutTensor e U' V' = cutTensor e (U * U') (V * V') := by
  ext x y
  simp only [cutTensor,of_apply,Matrix.mul_apply]
  rw [← sum_cut e]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [DecidableEq C] [DecidableEq A] [DecidableEq B] [Fintype D] in
private theorem stack_cut (p : C → M D) :
    stack p = cutTensor e (stack (fun a => p (e.symm (.inl a))))
      (stack (fun b => p (e.symm (.inr b)))) := by
  ext x y
  simp only [stack,cutTensor,of_apply]
  rw [← e.symm.prod_comp (fun c => p c (x c) (y c)),Fintype.prod_sum_type]

variable [DecidableEq D]

theorem act_cutTensor (g : Group C D) (U : Op A D) (V : Op B D) :
    act g (cutTensor e U V) = cutTensor e
      (act (fun a => g (e.symm (.inl a))) U) (act (fun b => g (e.symm (.inr b))) V) := by
  change stack (fun c => (g c).val) * cutTensor e U V * stack (fun c => (g c).inv) = _
  rw [stack_cut e,stack_cut e (fun c => (g c).inv),cutTensor_mul,cutTensor_mul]
  rfl

theorem turn_cutTensor (u : Compact C D) (U : Op A D) (V : Op B D) :
    turn u (cutTensor e U V) = cutTensor e
      (turn (fun a => u (e.symm (.inl a))) U) (turn (fun b => u (e.symm (.inr b))) V) := by
  change stack (fun c => (u c).val) * cutTensor e U V * stack (fun c => ((u⁻¹) c).val) = _
  rw [stack_cut e,stack_cut e (fun c => ((u⁻¹) c).val),cutTensor_mul,cutTensor_mul]
  rfl

theorem cutTensor_limit {U U' : Op A D} {V V' : Op B D}
    (hu : U' ∈ closure (orbit U)) (hv : V' ∈ closure (orbit V)) :
    cutTensor e U' V' ∈ closure (orbit (cutTensor e U V)) := by
  have left : Continuous (fun Z => cutTensor e Z V') := by
    apply continuous_matrix
    intro x y
    exact (continuous_id'.matrix_elem _ _).mul continuous_const
  apply closure_minimal _ (isClosed_closure.preimage left) hu
  rintro _ ⟨g,rfl⟩
  have right : Continuous (fun Z => cutTensor e (act g U) Z) := by
    apply continuous_matrix
    intro x y
    exact continuous_const.mul (continuous_id'.matrix_elem _ _)
  apply closure_minimal _ (isClosed_closure.preimage right) hv
  rintro _ ⟨k,rfl⟩
  apply subset_closure
  refine ⟨fun c => Sum.elim g k (e c),?_⟩
  simp only [act_cutTensor,Equiv.apply_symm_apply,Sum.elim_inl,Sum.elim_inr]

theorem cutTensor_minimal {U U' : Op A D} {V V' : Op B D}
    (mu : ∀ X ∈ closure (orbit U), normSq U' ≤ normSq X)
    (mv : ∀ Y ∈ closure (orbit V), normSq V' ≤ normSq Y) :
    ∀ Z ∈ closure (orbit (cutTensor e U V)), normSq (cutTensor e U' V') ≤ normSq Z := by
  intro Z hZ
  apply closure_minimal _ (isClosed_le continuous_const norm_cont) hZ
  rintro _ ⟨g,rfl⟩
  change normSq (cutTensor e U' V') ≤ normSq (act g (cutTensor e U V))
  rw [act_cutTensor,normSq_cutTensor,normSq_cutTensor]
  exact mul_le_mul (mu _ (subset_closure ⟨_,rfl⟩)) (mv _ (subset_closure ⟨_,rfl⟩))
    (norm_nonneg _) (norm_nonneg _)

end Cut

theorem cut_minimum {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {F : Alphabet D} {G H K : Instance F} (e : Color G ≃ Color H ⊕ Color K)
    (eq : network G = cutTensor e (network H) (network K))
    (R : Representative H) (S : Representative K) :
    ∃ T : Representative G, T.val = cutTensor e R.val S.val := by
  have limit := cutTensor_limit e R.limit S.limit
  have minimal := cutTensor_minimal e R.minimal S.minimal
  rw [← eq] at limit minimal
  refine ⟨⟨_,limit,balance limit minimal,?_,minimal⟩,rfl⟩
  exact fun x y => IsAlgebraic.mul (R.algebraic _ _) (S.algebraic _ _)

end Holant.Many
