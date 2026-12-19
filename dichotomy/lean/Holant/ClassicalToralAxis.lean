import Holant.ClassicalToralAdd

/-!
# Traceless toral restrictions

Subtracting the coordinate mean fixes each individual slot contribution
uniquely. Differences of labels on a single slot determine its whole
restriction, independently of the values at the other slots.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel Gauge Change Finset
open scoped Classical

variable {X K I : Type} [Fintype X]

def mean (u : X → ℝ) : ℝ := (∑ x, u x) / Fintype.card X

def center : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun u x := u x - mean u
  map_add' u v := by
    ext x
    simp only [mean,Pi.add_apply,sum_add_distrib,add_div]
    ring
  map_smul' r u := by
    ext x
    simp only [mean,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sum]
    ring

theorem centered [Nonempty X] (u : X → ℝ) : ∑ x, (center u) x = 0 := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  change (∑ x, (u x - mean u)) = 0
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mean,mul_div_cancel₀ _ h,sub_self]

theorem center_eq [Nonempty X] {u v : X → ℝ}
    (h : ∀ x y, u x - u y = v x - v y) : center u = center v := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := X)
  ext x
  have a := sum_congr (s₁ := univ) rfl (fun y _ => h x y)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at a
  change u x - mean u = v x - mean v
  unfold mean
  field_simp
  linarith

variable {T : I → Type} [DecidableEq I] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (t : Config T → K) (i : I)

def coordinate : (K → ℝ) →ₗ[ℝ] (T i → ℝ) where
  toFun p x := p (t (Function.update (Classical.arbitrary (Config T)) i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def axis : (K → ℝ) →ₗ[ℝ] (T i → ℝ) := center.comp (coordinate t i)

def image (L : Submodule ℝ (K → ℝ)) := L.map (axis t i)

theorem axis_sum (p : K → ℝ) : ∑ x, axis t i p x = 0 := centered (coordinate t i p)

theorem axis_diff (p : K → ℝ) (x y : T i) :
    axis t i p x - axis t i p y = coordinate t i p x - coordinate t i p y := by
  change coordinate t i p x - mean _ - (coordinate t i p y - mean _) = _
  ring

variable [Fintype I] {t} {p : K → ℝ} {z : ℝ} {y : ∀ i, T i → ℝ}

theorem axis_unique (h : ∀ a, p (t a) = z + ∑ j, y j (a j)) :
    axis t i p = center (y i) := by
  apply center_eq
  intro a b
  let f := Classical.arbitrary (Config T)
  change p (t (Function.update f i a)) - p (t (Function.update f i b)) = _
  rw [h,h,add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro k _ e
  rw [Function.update_of_ne e,Function.update_of_ne e,sub_self]

theorem coordinates (h : ∀ a, p (t a) = z + ∑ j, y j (a j)) :
    ∃ b, ∀ a, p (t a) = b + ∑ i, axis t i p (a i) := by
  refine ⟨z + ∑ i, mean (y i),fun a => ?_⟩
  simp only [h,fun i => axis_unique i h,center,LinearMap.coe_mk,AddHom.coe_mk,sum_sub_distrib]
  ring

theorem change_slot (h : ∀ a, p (t a) = z + ∑ j, y j (a j)) {a b : Config T}
    (e : ∀ j, j ≠ i → a j = b j) :
    p (t a) - p (t b) = axis t i p (a i) - axis t i p (b i) := by
  obtain ⟨_,w⟩ := coordinates h
  rw [w,w,add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  intro j _ hj
  rw [e j hj,sub_self]

end Slot.Toral

end Holant.Pauli

