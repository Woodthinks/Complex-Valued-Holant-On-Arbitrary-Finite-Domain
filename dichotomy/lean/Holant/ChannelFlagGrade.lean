import Holant.ChannelFlagTerminal

/-!
# Successive gradings

The zero layer is selected entry by entry. A single weight separating
the current blocks can always be updated to separate the new blocks.
This avoids retaining the earlier list of cocharacters.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


def grade (f : Input K D I) (w : C → D → ℝ) : Input K D I :=
  fun v r => if degree pin w v r = 0 then f v r else 0

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem active {f : Input K D I} {w : C → D → ℝ} {v : W} {r : I v → D} :
    grade pin f w v r ≠ 0 ↔ degree pin w v r = 0 ∧ f v r ≠ 0 := by
  by_cases h : degree pin w v r = 0 <;> simp [h,grade]

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem fixed_grade (f : Input K D I) (w : C → D → ℝ) : Fixed pin (grade pin f w) w :=
  fun _ _ hr => (active pin |>.mp hr).1

def Separates (z : C → D → ℝ) : Prop := ∀ c i j, z c i = z c j ↔ p c i = p c j

def Refines (q : C → D → D) (w : C → D → ℝ) : Prop :=
  ∀ c i j, q c i = q c j ↔ p c i = p c j ∧ w c i = w c j

def Graded (f : Input K D I) : Prop := ∃ z, Separates p z ∧ Fixed pin f z

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem initial (f : Input K D I) (i : D) : Graded pin (fun _ _ => i) f := by
  refine ⟨fun _ _ => 0,fun _ _ _ => iff_of_true rfl rfl,fun v r _ => ?_⟩
  exact sum_eq_zero fun j _ => by cases dual pin v j <;> simp [signed]

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem degree_add (z w : C → D → ℝ) (v : W) (r : I v → D) :
    degree pin (fun c i => z c i + w c i) v r = degree pin z v r + degree pin w v r := by
  unfold degree
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases dual pin v i <;> simp [signed]
  ring

theorem fixed_act {f : Input K D I} {g : Group K C D} {z : C → D → ℝ}
    (hg : Respects p g) (hz : Scalar p z) (hf : Fixed pin f z) :
    Fixed pin (Many.Local.act pin g f) z := by
  intro v r h
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hm (i : I v) : p (edge pin v i) (r i) = p (edge pin v i) (s i) := by
    have hn : Fiber.entry (g (edge pin v i)) (dual pin v i) (r i) (s i) ≠ 0 :=
      fun e => hs (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) e) _)
    cases h₀ : dual pin v i
    · rw [h₀] at hn
      exact (hg _).1 _ _ hn
    · rw [h₀] at hn
      exact ((hg _).2 _ _ hn).symm
  apply Eq.trans _ (hf v s (right_ne_zero_of_mul hs))
  exact sum_congr rfl fun i _ => congrArg (signed _) (hz _ _ _ (hm i))

variable [Fintype C]

omit [DecidableEq D] in
theorem separate_refinement {q : C → D → D} {z w : C → D → ℝ}
    (hz : Separates p z) (hq : Refines p q w) :
    ∃ a : ℝ, Separates q (fun c i => z c i + a * w c i) := by
  let bad := (univ : Finset (C × D × D)).image fun t =>
    (z t.1 t.2.2 - z t.1 t.2.1) / (w t.1 t.2.1 - w t.1 t.2.2)
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a,fun c i j => ?_⟩
  dsimp only
  rw [hq,← hz c i j]
  constructor
  · intro e
    have h : w c i = w c j := by
      by_contra h
      apply ha
      refine mem_image.mpr ⟨(c,i,j),mem_univ _,?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      rw [mul_sub]
      linarith
    rw [h] at e
    exact ⟨add_right_cancel e,h⟩
  · rintro ⟨h,t⟩
    rw [h,t]

theorem graded_step {f : Input K D I} {g : Group K C D} {q : C → D → D} {w : C → D → ℝ}
    (h : Graded pin p f) (hg : Respects p g) (hq : Refines p q w) :
    Graded pin q (grade pin (Many.Local.act pin g f) w) := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨a,ha⟩ := separate_refinement p hz hq
  refine ⟨_,ha,fun v r hr => ?_⟩
  obtain ⟨h₀,h₁⟩ := (active pin).mp hr
  have h₂ := fixed_act pin p hg (fun c i j => (hz c i j).mpr) he v r h₁
  rw [degree_add pin z (fun c i => a * w c i),degree_scale,h₂,h₀,mul_zero,zero_add]


end Physical

end Holant.Channel.Filtration