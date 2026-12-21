import Framework.Ports
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith

/-! A sum-of-squares proof of the pure-cut criterion. No normalization
or nonvanishing assumption on individual rows is required. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Ports
open scoped ComplexConjugate
variable {A D : Type} [DecidableEq A] [Fintype A] [Fintype D]

def red (f : Table A D) (s : Finset A) (x y : A → D) :=
  ∑ z, f (paste s x z) * conj (f (paste s y z))

def defect (f : Table A D) (s : Finset A) (x y : A → D) : ℝ :=
  (red f s x x * red f s y y).re - (red f s x y * red f s y x).re

private def inner {I : Type} [Fintype I] (x y : I → ℂ) := ∑ i, x i * conj (y i)

private theorem lagrange {I : Type} [Fintype I] (x y : I → ℂ) :
    ∑ i, ∑ j, Complex.normSq (x i * y j - x j * y i) =
      2 * ((inner x x * inner y y).re - (inner x y * inner y x).re) := by
  have h : ∑ i, ∑ j, (x i * y j - x j * y i) * conj (x i * y j - x j * y i) =
      (inner x x * inner y y + inner y y * inner x x) -
      (inner x y * inner y x + inner y x * inner x y) := by
    simp only [inner,Finset.sum_mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub,map_mul,map_mul]
    ring
  rw [mul_comm (inner y y),mul_comm (inner y x)] at h
  have e := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.add_re,Complex.sub_re] at e
  rw [e]
  ring

theorem squares (f : Table A D) (s : Finset A) (x y : A → D) :
    ∑ i, ∑ j, Complex.normSq (f (paste s x i) * f (paste s y j) -
      f (paste s x j) * f (paste s y i)) = 2 * defect f s x y :=
  lagrange (fun i => f (paste s x i)) (fun j => f (paste s y j))

theorem positive (f : Table A D) (s : Finset A) (x y : A → D) :
    0 ≤ defect f s x y := by
  have t := squares f s x y
  have e : 0 ≤ 2 * defect f s x y := by
    rw [← t]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith

theorem sep_iff (f : Table A D) (s : Finset A) :
    Sep f s ↔ ∀ x y, defect f s x y = 0 := by
  have eq (x y a b : A → D) :
      paste s (paste s x a) (paste s y b) = paste s x b := by
    funext i; by_cases hi : i ∈ s <;> simp [paste,hi]
  constructor
  · intro h x y
    have e := squares f s x y
    suffices 2 * defect f s x y = 0 by linarith
    rw [← e]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [h,eq,eq,sub_self,map_zero]
  · intro h x y
    have e := squares f s x y
    rw [h x y,mul_zero] at e
    have t := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
      fun _ _ => Complex.normSq_nonneg _)).mp e x (Finset.mem_univ _)
    have k := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Complex.normSq_nonneg _)).mp t y (Finset.mem_univ _)
    have same (u : A → D) : paste s u u = u := by funext i; simp [paste]
    rw [same,same,Complex.normSq_eq_zero,sub_eq_zero] at k
    exact k

theorem diag_ne {f : Table A D} (s : Finset A) (x : A → D) (hx : f x ≠ 0) :
    red f s x x ≠ 0 := by
  have pos : 0 < (red f s x x).re := by
    simp only [red,Complex.re_sum,Complex.mul_conj,Complex.ofReal_re]
    refine Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨x,Finset.mem_univ _,?_⟩
    rw [show paste s x x = x by funext i; simp [paste]]
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hx))
  exact fun z => by rw [z,Complex.zero_re] at pos; exact lt_irrefl _ pos

end Holant.Framework.Ports
