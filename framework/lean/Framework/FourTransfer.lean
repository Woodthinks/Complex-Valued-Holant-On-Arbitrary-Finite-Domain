import Framework.Positive
import Framework.Rows

/-! The one-wire table. Every ordinary binary transfer satisfies the same four constraints, independently of the chosen high-arity label. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Matrix

abbrev Mat := Matrix D D ℂ

def ends {A : Type} (a b : A) (j : Bool) := if j then b else a

structure Rule (r : Row) (M : Mat) : Prop where
  rigid : ∀ i j s t, M i j ≠ 0 → M s t ≠ 0 → i.1 ≠ s.1 → i=j
  flat : growth r=false → ∀ i j s t, M i j ≠ 0 → M s t ≠ 0 → M i j=M s t
  ample : pinned r=false → ∀ i, M i i ≠ 0

variable {c : Kind} {v e : ℕ} {r : Row} {M : Mat}

theorem entries (T : Diagram (lang r c) Bool) (n : bend T ≠ 0) :
    marked (graph T)=∅ ∧ ∃ β : ℂ, β ≠ 0 ∧ ∀ i j : D,
      bend T i j = (↑((graph T).eval (X r c) (ends i.1 j.1) : ℕ):ℂ)*
        (if i.2=j.2 then β else 0) := by
  have k : eval r (graph T) ≠ 0 := by
    intro z
    apply n
    ext i j
    rw [bend,of_apply,original,z];rfl
  have q := unmarked r k (by rw [Fintype.card_bool];exact lt_of_lt_of_le (by decide : 2<4) broad)
  obtain ⟨β,h,b⟩ := scalar_y q
  refine ⟨q,β,h,fun i j => ?_⟩
  have t : (fun u : Bool => if u then j else i) =
      both (ends i.1 j.1) (ends i.2 j.2) := by funext u;cases u <;> rfl
  rw [bend,of_apply,t,original,factor_xy,b]
  rfl

theorem rule (m : M ∈ ordinary (lang r c)) (n : M ≠ 0) : Rule r M := by
  obtain ⟨T,rfl⟩ := m
  obtain ⟨q,β,b,f⟩ := entries T n
  have p (a) := light_x r _ (no_mark q a)
  let U := (graph T).eval (X r c)
  have s {i j : D} (t : bend T i j ≠ 0) : U (ends i.1 j.1) ≠ 0 ∧ i.2=j.2 := by
    rw [f] at t
    exact ⟨Nat.cast_ne_zero.mp (left_ne_zero_of_mul t),
      by_contra fun h => right_ne_zero_of_mul t (ite_eq_right h)⟩
  constructor
  · intro i j k l u w d
    have a := (s u).1
    have h := (s w).1
    have z := fun {x y : Bool → K} (o : U x ≠ 0) (e : U y ≠ 0) =>
      independent (graph T) (X r c) (fun v => (p v).1) o e
    have e := distinct_const _ _ (z a h) (z h a) (fun t => d (congrFun t false))
    exact Prod.ext e (s u).2
  · intro t i j a d u w
    have k := transport (graph T) (X r c) (fun v => (p v).2.1 t) (s w).1 (s u).1
    rw [f,f,ite_eq_left (s u).2,ite_eq_left (s w).2,k]
  intro t i
  rw [f,ite_eq_left rfl,show ends i.1 i.1=(fun _ => i.1) by funext j;simp [ends]]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (constant_lift _ _ _ (fun v => (p v).2.2 t _))) b

theorem Rule.diagonal_form (a : Rule r M) (h : ∀ i, ∃ j, M i j ≠ 0) :
    M=diagonal (fun i => M i i) := by
  ext i j
  rw [diagonal_apply]
  by_cases e : i=j
  · subst j;simp
  rw [ite_eq_right e]
  by_contra n
  obtain ⟨t,u⟩ := h (i.1+1,0)
  exact e (a.rigid _ _ _ _ n u (by simp))

theorem Rule.unit (a : Rule r M) (p : pinned r=false) : IsUnit M := by
  rw [a.diagonal_form (fun i => ⟨i,a.ample p i⟩),isUnit_diagonal,Pi.isUnit_iff]
  exact fun i => isUnit_iff_ne_zero.mpr (a.ample p i)

theorem diagonals (h : M ∈ invertibleOrdinary (lang r c)) : M=diagonal (fun i => M i i) := by
  have a := rule h.1 (mem_invertibleOrdinary_iff.mp h).2.ne_zero
  apply a.diagonal_form
  intro i
  by_contra! n
  exact h.2 (det_eq_zero_of_row_eq_zero i n)

end Holant.Framework.Examples
