import Holant.ChannelFlagScanGate
import Holant.ChannelFlagScanCenter

/-!
# Reduction of the coordinate projectors and partial exchanges
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Controlled.Axes Link
open scoped Classical Kronecker

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]
    (e : Word X ↪ D) (i : I) {G : View K D}

open Holant.Descent
variable {v : Place K}

def Red (v : Place K) (a : ℂ) (b : K) : Prop :=
  ∃ x : v.A, v.A.subtype x = a ∧ v.reduce x = b

variable {a c : ℂ} {b d : K}

theorem Red.zero : Red v 0 0 := ⟨0,map_zero _,map_zero _⟩

theorem Red.one : Red v 1 1 := ⟨1,map_one _,map_one _⟩

theorem Red.mul (h : Red v a b) (k : Red v c d) : Red v (a*c) (b*d) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := k
  exact ⟨x*y,map_mul _ _ _,map_mul _ _ _⟩

theorem Red.sum {J : Type} [Fintype J] {u : J → ℂ} {w : J → K}
    (h : ∀ j, Red v (u j) (w j)) : Red v (∑ j, u j) (∑ j, w j) := by
  choose x hx using h
  exact ⟨∑ j, x j,by rw [map_sum]; exact sum_congr rfl fun j _ => (hx j).1,
    by rw [map_sum]; exact sum_congr rfl fun j _ => (hx j).2⟩

theorem At.reduces {A : Op ℂ D} {B : Op K D} (h : At v G A)
    (k : ∀ i j, Red v (A i j) (B i j)) : Stable G B := by
  obtain ⟨E,rfl,he⟩ := h
  have hu : v.reduce.mapMatrix E = B := by
    ext i j
    obtain ⟨x,hx,hx'⟩ := k i j
    exact congrArg v.reduce (show E i j = x from Subtype.ext hx.symm) |>.trans hx'
  exact hu ▸ he

omit [Fintype D] [∀ i, DecidableEq (X i)] in
theorem red_extend {A : Op ℂ (Word X)} {B : Op K (Word X)}
    (h : ∀ x y, Red v (A x y) (B x y)) (x y : D) :
    Red v (extend e A x y) (extend e B x y) := by
  have hi (c : D) (j : Word X) : Red v (inc ℂ e c j) (inc K e c j) := by
    by_cases h : c = e j
    · simp only [inc,Matrix.of_apply,ite_eq_left h]
      exact Red.one
    simp only [inc,Matrix.of_apply,ite_eq_right h]
    exact Red.zero
  simp only [extend,Matrix.mul_apply,transpose_apply]
  exact Red.sum fun j => (Red.sum fun k => (hi x k).mul (h k j)).mul (hi y j)

omit [Fintype D] in
theorem red_project (x y : D) : Red v (extend e 1 x y) (extend e 1 x y) := by
  apply red_extend
  intro a b
  by_cases h : a = b
  · subst b; simpa using (Red.one (v := v) : Red v 1 1)
  rw [one_apply_ne h,one_apply_ne h]
  exact Red.zero

omit [Fintype D] in
theorem red_gate (x y : D × D) :
    Red v (gate e i ℂ x y) (gate e i K x y) := by
  have u (a b : X i) : ∀ x y : Word X,
      Red v (axis i (Matrix.single a b 1) x y) (axis i (Matrix.single a b 1) x y) := by
    intro q r
    by_cases h : ∀ j, j ≠ i → q j = r j
    · rw [axis_at _ _ _ _ h,axis_at _ _ _ _ h,Matrix.single_apply,Matrix.single_apply]
      split
      · exact Red.one
      exact Red.zero
    rw [axis_away _ _ _ _ h,axis_away _ _ _ _ h]
    exact Red.zero
  simp only [gate,Matrix.sum_apply]
  exact Red.sum fun a => Red.sum fun b =>
    (red_extend e (u a b) _ _).mul (red_extend e (u b a) _ _)


end ReplayOp
end Holant.Channel.Filtration