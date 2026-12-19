import Holant.ChannelFlagBound

/-!
# Coordinate slices and adapted bases

Choose a filtration splitting on a subspace by comparing the ambient
flag to the two-level flag that marks this subspace. The construction
will be applied to one tensor position with its spectators fixed.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}

def inc (K : Type) [Field K] (e : Y ↪ X) : Matrix X Y K :=
  Matrix.of fun i j => if i = e j then 1 else 0

variable (e : Y ↪ X)

omit [Fintype Y] [DecidableEq Y] in
theorem mul_inc {Z : Type} (A : Matrix Z X K) (i : Z) (j : Y) :
    (A * inc K e) i j = A i (e j) := by
  simp [inc,Matrix.mul_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem inc_mul {Z : Type} (A : Matrix X Z K) (i : Y) (j : Z) :
    ((inc K e)ᵀ * A) i j = A (e i) j := by
  simp [inc,Matrix.mul_apply]

omit [Fintype Y] in
theorem inc_left : (inc K e)ᵀ * inc K e = 1 := by
  ext i j
  rw [inc_mul]
  simp [inc,Matrix.one_apply]

omit [Fintype X] [DecidableEq Y] in
theorem inc_at {Z : Type} (A : Matrix Y Z K) (i : Y) (j : Z) :
    (inc K e * A) (e i) j = A i j := by
  simp [inc,Matrix.mul_apply]

omit [Fintype X] [DecidableEq Y] in
theorem inc_out {Z : Type} (A : Matrix Y Z K) (i : X) (hi : i ∉ Set.range e) (j : Z) :
    (inc K e * A) i j = 0 := by
  have h (k : Y) : i ≠ e k := fun g => hi ⟨k,g.symm⟩
  simp [inc,Matrix.mul_apply,h]

def cutoff (i : X) : ℝ := if i ∈ Set.range e then 0 else 1

def corner (A : Matrix X X K) := (inc K e)ᵀ * A * inc K e

omit [DecidableEq Y] in
theorem act_inc {A : Matrix X X K} (ha : Down (cutoff e) (cutoff e) A) :
    A * inc K e = inc K e * corner e A := by
  ext i j
  rw [mul_inc]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hi
    rw [inc_at,corner,mul_inc,inc_mul]
  rw [inc_out e _ _ hi]
  by_contra hn
  have h := ha _ _ hn
  simp [cutoff,hi] at h
  exact one_pos.not_ge h

theorem corner_mul {A B : Matrix X X K} (h : A * B = 1)
    (hb : Down (cutoff e) (cutoff e) B) : corner e A * corner e B = 1 := by
  change ((inc K e)ᵀ * A * inc K e) * corner e B = _
  rw [Matrix.mul_assoc,← act_inc e hb,← Matrix.mul_assoc,Matrix.mul_assoc _ A,
    h,Matrix.mul_one,inc_left]

def part {A : (Matrix X X K)ˣ} (ha : Triangular.Iso (cutoff e) (cutoff e) A) :
    (Matrix Y Y K)ˣ :=
  ⟨corner e A.val,corner e A.inv,corner_mul e A.val_inv ha.2,corner_mul e A.inv_val ha.1⟩

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem inc_down (u : X → ℝ) : Down (u ∘ e) u (inc K e) := by
  intro i j h
  by_cases he : i = e j
  · simp [he]
  simp [inc,he] at h

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem inc_back (u : X → ℝ) : Down u (u ∘ e) (inc K e)ᵀ := by
  intro i j h
  by_cases he : j = e i
  · simp [he]
  simp [inc,he] at h


end Controlled
end Holant.Channel.Filtration