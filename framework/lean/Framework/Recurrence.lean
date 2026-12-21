import Framework.Difference

/-! A common annihilator yields a consecutive sampling window, without
dividing by differences of eigenvalues. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Holant.Framework.Difference
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def applyList (k : ℕ) : List ℂ → End ℂ (ℕ → V)
  | [] => 1
  | a :: l => applyList k l * step a ^ k

theorem killed {f : ℕ → V} {u : ℂ} {s : List ℂ} {d : ℕ} (hu : u ∈ s)
    (hf : (step u ^ d) f = 0) : applyList d s f = 0 := by
  induction s generalizing f with
  | nil => simp at hu
  | cons a l ih =>
    rw [applyList,End.mul_apply]
    rcases List.mem_cons.mp hu with rfl|h
    · rw [hf,map_zero]
    apply ih h
    rw [← End.mul_apply,((steps_commute u a).pow_pow d d).eq,End.mul_apply,hf,map_zero]

variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem map_step (L : V →ₗ[ℂ] W) (f : ℕ → V) (u : ℂ) (k : ℕ) :
    L ∘ ((step u ^ k) f) = (step u ^ k) (L ∘ f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' (step u : End ℂ (ℕ → W)),End.mul_apply,End.mul_apply,← ih]
    funext i
    simp [step_apply]

theorem map_applyList (L : V →ₗ[ℂ] W) (f : ℕ → V) (k : ℕ) (s : List ℂ) :
    L ∘ (applyList k s f) = applyList k s (L ∘ f) := by
  induction s generalizing f with
  | nil => simp [applyList]
  | cons a l ih =>
    rw [applyList,applyList,End.mul_apply,End.mul_apply,ih,map_step]

variable (S : Submodule ℂ V)

theorem unwind (a : ℂ) (f : ℕ → V) (hf : f 0 ∈ S)
    (hs : ∀ i, step a f i ∈ S) (j : ℕ) : f j ∈ S := by
  induction j with
  | zero => exact hf
  | succ i ih =>
    have t := S.add_mem (hs i) (S.smul_mem a ih)
    rwa [step_apply,sub_add_cancel] at t

theorem back (a : ℂ) (k b : ℕ) (f : ℕ → V)
    (h : (∀ i < b, (step a ^ k) f i ∈ S) → ∀ i, (step a ^ k) f i ∈ S)
    (hf : ∀ i < b+k, f i ∈ S) (j : ℕ) : f j ∈ S := by
  induction k generalizing f j with
  | zero => simpa using h (by simpa using hf) j
  | succ k ih =>
    rw [pow_succ,End.mul_apply] at h
    refine unwind S a f (hf 0 (by omega)) (fun i => ih (step a f) h ?_ i) j
    intro i hi
    exact S.sub_mem (hf _ (by omega)) (S.smul_mem _ (hf i (by omega)))

theorem window {f : ℕ → V} {d : ℕ} {s : List ℂ} (h : applyList d s f = 0)
    (hf : ∀ i < s.length*d, f i ∈ S) (j : ℕ) : f j ∈ S := by
  induction s generalizing f j with
  | nil => rw [applyList,End.one_apply] at h; rw [h,Pi.zero_apply]; exact S.zero_mem
  | cons a l ih =>
    rw [applyList,End.mul_apply] at h
    rw [List.length_cons,Nat.succ_mul] at hf
    exact back S a d (l.length*d) f (ih h) hf j

end Holant.Framework.Difference
