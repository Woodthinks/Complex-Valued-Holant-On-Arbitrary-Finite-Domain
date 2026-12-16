import Holant.CoverSeparation
import Holant.Replicas

/-! Independent replicas of a balanced four-tensor satisfy the enlarged
balance equations. A cut of a replicated cover gives one and the same
permutation pair on every replica. Consequently fixed-degree simultaneous
substitution of the adjoint is a linear identity on actual cut covers. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Invariant

open Gauge _root_.Holant.Directed

variable {D J S : Type} [Fintype J]

def joint (t : J → Four D) : Four (J → D) :=
  fun p => ∏ j, t j (fun i => p i j)

def copies (J : Type) [Fintype J] (T : Four D) : Four (J → D) := joint (fun _ => T)

theorem loop_joint (t : J → Four D) (b : Bool) (u v x y : J → D) :
    loop (joint t) b u v x y = ∏ j, loop (t j) b (u j) (v j) (x j) (y j) := by
  cases b <;> simp only [loop,Bool.false_eq_true,ite_false,ite_true,joint] <;>
    refine Finset.prod_congr rfl fun j _ => congrArg (t j) ?_ <;>
    funext p <;> rcases p with ⟨_|_, _|_⟩ <;> rfl

variable [DecidableEq J] [Fintype D]

theorem balanced_joint (t : J → Four D) (h : ∀ j, Balanced (t j)) : Balanced (joint t) := by
  intro b i k
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun j _ => h j b (i j) (k j))
  simp only [Fintype.prod_sum] at he
  simpa only [loop_joint,star_prod,← Finset.prod_mul_distrib] using he

theorem copies_balanced {T : Four D} (h : Balanced T) : Balanced (copies J T) :=
  balanced_joint _ fun _ => h

variable [Fintype S] [DecidableEq S]

def swapSheets (J S D : Type) : Words S (J → D) ≃ (J → Words S D) where
  toFun x j s b := x s b j
  invFun x s b j := x j s b
  left_inv _ := rfl
  right_inv _ := rfl

theorem close_joint (t : J → S → Four D) (σ : Bool → Equiv.Perm S) :
    close σ (fun s => joint fun j => t j s) = ∏ j, close σ (t j) := by
  unfold close
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (swapSheets J S D)
  intro x
  simp only [body,stack,op,Matrix.of_apply,joint]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun s _ => congrArg (t j s) ?_
  funext p
  rcases p with ⟨a,_|_⟩ <;> rfl

theorem cut_joint (T : Four D) (s : CutIndex) (R : J → Four D) :
    cut (copies J T) s (joint R) = ∏ j, cut T s (R j) := by
  have e : marked (n := s.1) (copies J T) (joint R) =
      fun i => joint (fun j => marked T (R j) i) := by
    funext i
    cases i <;> rfl
  change close _ (marked _ _) = ∏ j, close _ (marked _ _)
  rw [e]
  exact close_joint (fun j => marked T (R j)) _

theorem adjoint_joint (T : Four D) (R : J → Four D) :
    adjoint (copies J T) (joint R) = ∏ j, adjoint T (R j) := by
  change hsPair _ _ = ∏ j, hsPair _ _
  unfold hsPair
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Wiring.transpose Port J D)
  intro x
  simp only [copies,joint,star_prod,Finset.prod_mul_distrib]
  rfl

variable [DecidableEq D]

theorem joint_span {T : Four D} (h : Balanced T) :
    (fun R : J → Four D => ∏ j, adjoint T (R j)) ∈
      Submodule.span ℂ (Set.range (fun s : CutIndex => fun R : J → Four D =>
        ∏ j, cut T s (R j))) := by
  let L : Module.Dual ℂ (Four (J → D)) →ₗ[ℂ] ((J → Four D) → ℂ) :=
    { toFun := fun φ R => φ (joint R)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : L (adjoint (copies J T)) ∈ (Submodule.span ℂ (Set.range (cut (copies J T)))).map L :=
    ⟨_,adjoint_span (copies_balanced (J := J) h),rfl⟩
  rw [Submodule.map_span, ← Set.range_comp] at hv
  have e : L (adjoint (copies J T)) = fun R => ∏ j, adjoint T (R j) :=
    funext (adjoint_joint T)
  have ef : L ∘ cut (copies J T) = fun s R => ∏ j, cut T s (R j) :=
    funext fun s => funext (cut_joint T s)
  rw [e,ef] at hv
  exact hv

end Holant.Invariant
