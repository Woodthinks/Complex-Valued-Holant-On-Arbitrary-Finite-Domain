import Holant.ManyTurn
import Holant.AngleDeficit

/-! The weights of the diagonal torus add along the edges. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Invariant Gauge

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq C] in
theorem stack_diagonal (f : C → D → ℂ) :
    stack (fun a => diagonal (f a)) = diagonal (fun x => ∏ a, f a (x a)) := by
  ext x y
  simp only [stack,of_apply,diagonal_apply,Fintype.prod_ite_zero,← funext_iff]

omit [Fintype D] in
theorem slot_diagonal (a : C) (h : D → ℂ) :
    slot a (diagonal h) = diagonal (fun x => h (x a)) := by
  let f := fun b : C => fun i => if b = a then h i else 1
  have he : Function.update (fun _ => (1 : M D)) a (diagonal h) = fun b => diagonal (f b) := by
    funext b
    by_cases hb : b = a
    · simp [hb,f]
    · simp [hb,f,diagonal_one]
  rw [slot,he,stack_diagonal]
  congr 1
  funext x
  simp [f]

abbrev Weights (C D : Type) := C → D → ℝ

def freq (r : Weights C D) (x : C → D) := ∑ a, r a (x a)
def exponent (r : Weights C D) (x y : C → D) := freq r x - freq r y
def phases (r : Weights C D) : Compact C D := fun a => phaseRot (r a)

theorem slot_mean {T : Op C D} (h : Balanced T) (a : C) (s : D → ℝ) :
    (∑ x, ∑ y, (s (x a) - s (y a)) * Complex.normSq (T x y)) = 0 := by
  have e := h a (diagonal fun i => (s i : ℂ))
  rw [stress,slot_diagonal,pair] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,← e]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Matrix.sub_apply,
    diagonal_mul,mul_diagonal,Complex.star_def,← Complex.mul_conj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mean_zero {T : Op C D} (h : Balanced T) (r : Weights C D) :
    (∑ x, ∑ y, exponent r x y * Complex.normSq (T x y)) = 0 := by
  have e := Finset.sum_eq_zero (s := Finset.univ) fun a _ => slot_mean h a (r a)
  rw [Finset.sum_comm] at e
  rw [← e]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm (f := fun a : C => fun y => _)]
  simp only [exponent,freq,← Finset.sum_sub_distrib,Finset.sum_mul]

omit [DecidableEq C] in
theorem phases_diag (r : Weights C D) :
    whole (phases r) = diagonal (fun x => cis (freq r x)) := by
  change stack (fun a => diagonal fun i => cis (r a i)) = _
  rw [stack_diagonal]
  simp only [freq,cis,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

theorem phases_act (r : Weights C D) (T : Op C D) (x y : C → D) :
    turn (phases r) T x y = T x y * cis (exponent r x y) := by
  rw [turn,whole_inv,phases_diag,star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul]
  change cis (freq r x) * T x y * star (cis (freq r y)) = _
  rw [← cis_neg,exponent,sub_eq_add_neg]
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

end Holant.Many
