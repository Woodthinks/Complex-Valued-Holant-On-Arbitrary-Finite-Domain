import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Finite differences for generalized exponential sequences.
A product of r chains of lengths at most a has length at most
r (a - 1) + 1 at the product eigenvalue. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Difference
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def shift : End ℂ (ℕ → V) where
  toFun f i := f (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def step (a : ℂ) : End ℂ (ℕ → V) := shift - a • 1

theorem step_apply (a : ℂ) (f : ℕ → V) (i : ℕ) :
    step a f i = f (i+1) - a • f i := rfl

theorem steps_commute (a b : ℂ) :
    Commute (step a : End ℂ (ℕ → V)) (step b) := by
  change step a * step b = (step b * step a : End ℂ (ℕ → V))
  ext f i
  simp only [End.mul_apply,step_apply]
  module

theorem step_shift (a : ℂ) : Commute (step a : End ℂ (ℕ → V)) shift := by
  change step a * shift = (shift * step a : End ℂ (ℕ → V))
  rfl

theorem product_step (a b : ℂ) (f g : ℕ → ℂ) :
    step (a*b) (f*g) = step a f * shift g + a • (f * step b g) := by
  funext i
  simp only [step_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change _ = _ * g (i+1) + _
  ring

theorem lower {a : ℂ} {m : ℕ} {f : ℕ → V}
    (h : (step a ^ (m+1)) f = 0) : (step a ^ m) (step a f) = 0 := by
  rwa [pow_succ,End.mul_apply] at h

theorem product {a b : ℂ} {m n : ℕ} {f g : ℕ → ℂ}
    (hf : (step a ^ m) f = 0) (hg : (step b ^ n) g = 0) :
    (step (a*b) ^ (m+n-1)) (f*g) = 0 := by
  induction m generalizing f g n with
  | zero =>
    rw [pow_zero,End.one_apply] at hf
    rw [hf,zero_mul,map_zero]
  | succ m ih =>
    induction n generalizing g with
    | zero =>
      rw [pow_zero,End.one_apply] at hg
      rw [hg,mul_zero,map_zero]
    | succ n jh =>
      have hs : (step b ^ (n+1)) (shift g) = 0 := by
        rw [← End.mul_apply,((step_shift b).pow_left _).eq,End.mul_apply,hg,map_zero]
      have L := ih (lower hf) hs
      have R := jh (lower hg)
      rw [show m+(n+1)-1 = m+n by omega] at L
      rw [show m+1+n-1 = m+n by omega] at R
      rw [show m+1+(n+1)-1 = m+n+1 by omega,pow_succ,End.mul_apply,
        product_step,map_add,map_smul,L,R,smul_zero,add_zero]

theorem many {I : Type} (s : Finset I) (u : I → ℂ) (f : I → ℕ → ℂ) {a : ℕ}
    (hf : ∀ i, (step (u i) ^ (a+1)) (f i) = 0) :
    (step (∏ i ∈ s, u i) ^ (s.card*a+1)) (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,Nat.zero_mul,Nat.zero_add,pow_one]
    funext i
    simp [step_apply]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.succ_mul,show s.card*a+a+1 = (a+1)+(s.card*a+1)-1 by omega]
    exact product (hf i) ih

end Holant.Framework.Difference
