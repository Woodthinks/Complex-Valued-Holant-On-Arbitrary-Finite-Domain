import Holant.ManyCut
import Holant.ManyReplica
import Holant.Cone

/-! Synchronized cuts give every homogeneous moment of the adjoint. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Invariant Interpolation

variable {C S J D : Type} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
  [Fintype D] [Fintype S] [DecidableEq S]

def swapSheets (C J S D : Type) : Words C S (J → D) ≃ (J → Words C S D) where
  toFun x j s b := x s b j
  invFun x s b j := x j s b
  left_inv _ := rfl
  right_inv _ := rfl

theorem close_joint (t : J → S → Op C D) (σ : C → Equiv.Perm S) :
    close σ (fun s => joint fun j => t j s) = ∏ j, close σ (t j) := by
  unfold close
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (swapSheets C J S D)
  intro x
  simp only [stack,Matrix.of_apply,joint]
  rw [Finset.prod_comm]
  rfl

theorem cut_joint (T : Op C D) (s : CutIndex C) (R : J → Op C D) :
    cut (copies J T) s (joint R) = ∏ j, cut T s (R j) := by
  have e : marked (n := s.1) (copies J T) (joint R) =
      fun i => joint (fun j => marked T (R j) i) := by
    funext i
    cases i <;> rfl
  change close _ (marked _ _) = ∏ j, close _ (marked _ _)
  rw [e]
  exact close_joint (fun j => marked T (R j)) _

theorem adjoint_joint (T : Op C D) (R : J → Op C D) :
    adjoint (copies J T) (joint R) = ∏ j, adjoint T (R j) := by
  exact pair_joint _ _

variable [DecidableEq D]

theorem joint_span {T : Op C D} (h : Balanced T) :
    (fun R : J → Op C D => ∏ j, adjoint T (R j)) ∈
      Submodule.span ℂ (Set.range (fun s : CutIndex C => fun R : J → Op C D =>
        ∏ j, cut T s (R j))) := by
  let L : Module.Dual ℂ (Op C (J → D)) →ₗ[ℂ] ((J → Op C D) → ℂ) :=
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



abbrev Entry (C D : Type) := (C → D) × (C → D)

def cutTable (T : Op C D) (s : CutIndex C) : Entry C D → ℂ :=
  fun x => cut T s (Matrix.single x.1 x.2 1)

theorem cutTable_formula (T : Op C D) (s : CutIndex C) (y : Entry C D) :
    cutTable T s y =
      ∑ x : Words C (Option (Fin s.1)) D,
        if x none = y.1 ∧ shuffle s.2 x none = y.2 then
          ∏ i, T (x (some i)) (shuffle s.2 x (some i)) else 0 := by
  simp only [cutTable,cut,LinearMap.coe_mk,AddHom.coe_mk,close_marked,Matrix.single_apply,
    ite_mul,one_mul,zero_mul,eq_comm (a := y.1),eq_comm (a := y.2)]

theorem adjoint_single (T : Op C D) (x : Entry C D) :
    adjoint T (Matrix.single x.1 x.2 1) = star (T x.1 x.2) := by
  change pair _ _ = _
  simp [pair,Matrix.single_apply,ite_and]

theorem conjugate_in_cone {T : Op C D} (ht : Balanced T) :
    (fun i : Entry C D => star (T i.1 i.2)) ∈ cone (Set.range (cutTable T)) := by
  apply mem_cone_of_powers
  intro n
  let L : ((Fin n → Op C D) → ℂ) →ₗ[ℂ] ((Fin n → Entry C D) → ℂ) :=
    { toFun := fun f y => f (fun i => Matrix.single (y i).1 (y i).2 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : L (fun R : Fin n → Op C D => ∏ j, adjoint T (R j)) ∈
      (Submodule.span ℂ (Set.range (fun s : CutIndex C => fun R : Fin n → Op C D =>
        ∏ j, cut T s (R j)))).map L :=
    ⟨_,joint_span ht,rfl⟩
  rw [Submodule.map_span,← Set.range_comp] at hv
  have e : L (fun R : Fin n → Op C D => ∏ j, adjoint T (R j)) =
      Interpolation.power n (fun i : Entry C D => star (T i.1 i.2)) := by
    funext y
    exact Finset.prod_congr (s₁ := Finset.univ) rfl fun j _ => adjoint_single T (y j)
  rw [e] at hv
  rw [layer,← Set.range_comp]
  exact hv

end Holant.Many
