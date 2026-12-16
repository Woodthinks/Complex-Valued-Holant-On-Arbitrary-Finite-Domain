import Holant.Transitions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Projective row directions and elimination

This file supplies the arithmetic part of the uniform elimination
proposition in Section 6. A direction is the row divided by its first
nonzero entry in a fixed enumeration. The zero row has direction zero.
The definitions use the supplied order and equality tests on the field.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

variable {Z K X : Type} [Field K] [DecidableEq K]

def Live (v : Z → K) := ∃ z, v z ≠ 0

/-- Proportionality by a nonzero scalar, with zero rows allowed. -/
def Proportional (v w : Z → K) := ∃ c : K, c ≠ 0 ∧ ∀ z, w z = c * v z

def pivot (order : List Z) (v : Z → K) : Option Z :=
  order.find? (fun z => decide (v z ≠ 0))

def direction (order : List Z) (v : Z → K) : Z → K :=
  match pivot order v with
  | none => 0
  | some z => fun k => v k / v z

variable {order : List Z} {v w : Z → K} {z : Z}

theorem pivot_nonzero (h : pivot order v = some z) : v z ≠ 0 := by
  unfold pivot at h
  have hp := List.find?_some h
  exact of_decide_eq_true hp

theorem pivot_exists (all : ∀ z, z ∈ order) (hv : Live v) :
    ∃ z, pivot order v = some z := by
  obtain ⟨i,hi⟩ := hv
  cases h : pivot order v with
  | some z => exact ⟨z,rfl⟩
  | none =>
    have hh := List.find?_eq_none.mp h i (all i)
    simp [hi] at hh

theorem direction_at_pivot (h : pivot order v = some z) :
    direction order v z = 1 := by
  rw [direction, h]
  exact div_self (pivot_nonzero h)

theorem direction_scale (h : pivot order v = some z) (k : Z) :
    v z * direction order v k = v k := by
  rw [direction, h]
  exact mul_div_cancel₀ _ (pivot_nonzero h)

theorem direction_live_iff (all : ∀ z, z ∈ order) :
    Live (direction order v) ↔ Live v := by
  constructor
  · rintro ⟨k,hk⟩
    cases h : pivot order v with
    | none => simp [direction,h] at hk
    | some z => exact ⟨z,pivot_nonzero h⟩
  · intro hv
    obtain ⟨z,hz⟩ := pivot_exists all hv
    exact ⟨z, by rw [direction_at_pivot hz]; exact one_ne_zero⟩

theorem Proportional.pivot_eq (h : Proportional v w) :
    pivot order v = pivot order w := by
  obtain ⟨c,hc,he⟩ := h
  unfold pivot
  have hfun : (fun i => decide (v i ≠ 0)) = (fun i => decide (w i ≠ 0)) := by
    funext i
    simp [he, hc]
  rw [hfun]

theorem Proportional.direction_eq (h : Proportional v w) :
    direction order v = direction order w := by
  have hp := h.pivot_eq (order := order)
  obtain ⟨c,hc,he⟩ := h
  unfold direction
  rw [← hp]
  cases pivot order v with
  | none => rfl
  | some z =>
    funext i
    change v i / v z = w i / w z
    rw [he, he, mul_div_mul_left _ _ hc]

theorem of_direction_eq (all : ∀ z, z ∈ order)
    (hv : Live v) (hw : Live w) (h : direction order v = direction order w) :
    Proportional v w := by
  obtain ⟨i,hi⟩ := pivot_exists all hv
  obtain ⟨j,hj⟩ := pivot_exists all hw
  have hvi := pivot_nonzero hi
  have hwj := pivot_nonzero hj
  refine ⟨w j / v i, div_ne_zero hwj hvi, ?_⟩
  intro k
  calc
    w k = w j * direction order w k := (direction_scale hj k).symm
    _ = w j * (v k / v i) := by rw [← h, direction, hi]
    _ = _ := by ring

omit [DecidableEq K] in
theorem proportional_iff_minors (hv : Live v) (hw : Live w) :
    Proportional v w ↔ ∀ z t, v z * w t = w z * v t := by
  constructor
  · rintro ⟨c,_,he⟩ z t
    rw [he, he]
    ring
  · intro h
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := hw
    have hwi : w i ≠ 0 := fun e => (mul_ne_zero hi hj) ((h i j).trans (by rw [e,zero_mul]))
    refine ⟨w i / v i, div_ne_zero hwi hi, ?_⟩
    intro k
    rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm]
    exact h i k

section Entries

variable [Fintype Z]

/-- The selected entry and precomputed multiplier of a direction. -/
def advice (order : List Z) (v : Z → K) : Option (Z × K) :=
  match pivot order v with
  | none => none
  | some z =>
    let r := ∑ k, direction order v k
    if r = 0 then none else some (z,r)

/-- Reading a compiled entry uses zero or one call to the old oracle. -/
def read (a : Option (Z × K)) (v : Z → K) : K :=
  match a with
  | none => 0
  | some (z,r) => v z * r

omit [DecidableEq K] [Fintype Z] in
theorem read_agrees (a : Option (Z × K)) (v w : Z → K)
    (h : ∀ z r, a = some (z,r) → v z = w z) : read a v = read a w := by
  rcases a with _ | ⟨z,r⟩
  · rfl
  · unfold read
    change v z * r = w z * r
    rw [h z r rfl]

theorem advice_correct (all : ∀ z, z ∈ order) (v : Z → K) :
    read (advice order v) v = ∑ z, v z := by
  cases hp : pivot order v with
  | none =>
    have h : ∀ i, v i = 0 := by
      intro i
      by_contra hi
      obtain ⟨_,h⟩ := pivot_exists all (show Live v from ⟨i,hi⟩)
      rw [hp] at h
      contradiction
    rw [advice,hp]
    simp only [read,h,Finset.sum_const_zero]
  | some z =>
    have he : v z * (∑ k, direction order v k) = ∑ k, v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => direction_scale hp k
    rw [← he]
    by_cases h : ∑ k, direction order v k = 0 <;> simp [advice, hp, h, read]

theorem advice_equal (all : ∀ z, z ∈ order) (hv : Live v) (hw : Live w)
    (h : direction order v = direction order w) : advice order v = advice order w := by
  have hprop := of_direction_eq all hv hw h
  unfold advice
  rw [hprop.pivot_eq (order := order),h]

theorem advice_survives (all : ∀ z, z ∈ order) (v : Z → K) :
    (advice order v).isSome = true ↔ ∑ z, v z ≠ 0 := by
  rw [← advice_correct all]
  unfold advice
  cases hp : pivot order v with
  | none => simp [read]
  | some z =>
    by_cases h : ∑ k, direction order v k = 0 <;> simp [read, h, pivot_nonzero hp]

/-- Entry lookup after eliminating one variable. The classifier is
supplied by the support of each retained class. -/
def lookup (order : List Z) (F : X → Z → K) (members : X → X → Bool)
    (reps : List X) (x : X) : Option (Z × K) :=
  (reps.find? fun r => members r x).bind (fun r => advice order (F r))

theorem lookup_correct (all : ∀ z, z ∈ order) (F : X → Z → K) (members : X → X → Bool)
    (reps : List X)
    (test : ∀ r ∈ reps, ∀ x, members r x = true ↔
      Live (F r) ∧ Live (F x) ∧ direction order (F r) = direction order (F x))
    (cover : ∀ x, Live (F x) → ∃ r ∈ reps, members r x = true) (x : X) :
    read (lookup order F members reps x) (F x) = ∑ k, F x k := by
  unfold lookup
  cases h : reps.find? (fun r => members r x) with
  | none =>
    have hz (k : Z) : F x k = 0 := by
      by_contra hk
      obtain ⟨r,hr,hx⟩ := cover x ⟨k,hk⟩
      exact List.find?_eq_none.mp h r hr hx
    simp [read,hz]
  | some r =>
    have hr := List.mem_of_find?_eq_some h
    have hm := List.find?_some h
    obtain ⟨hl,hx,he⟩ := (test r hr x).mp hm
    change read (advice order (F r)) (F x) = _
    rw [advice_equal all hl hx he]
    exact advice_correct all _

end Entries

end Holant.ClassicalSum

