import Holant.CookTaskHard
import Holant.CookRadix

/-!
# Hardness of a positive two-state partition function

Each ordered edge of a directed multigraph contributes a factor of two
precisely when both endpoints are selected. Cloning loops and forbidden
pairs realizes the score |S| + n times the number of conflicts in S.
Evaluation at base 2^(n+1) contains the exact-size answer in one digit.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook
open Oracle Encoding
open scoped Classical

namespace Task
variable (t : Task)

def hit (σ : Fin t.n → Bool) (i j : Fin t.n) : ℕ :=
  if t.bad i j ∧ σ i = true ∧ σ j = true then 1 else 0

def violations (σ : Fin t.n → Bool) := ∑ i, ∑ j, t.hit σ i j

def score (σ : Fin t.n → Bool) := weight σ + t.n * t.violations σ

theorem clean (σ : Fin t.n → Bool) :
    t.violations σ = 0 ↔ ∀ i j, σ i = true → σ j = true → ¬ t.bad i j := by
  unfold violations
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,forall_true_left]
  apply forall_congr'
  intro i
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,forall_true_left]
  apply forall_congr'
  intro j
  unfold hit
  split
  · rename_i h
    exact iff_of_false (by decide) (fun k => k h.2.1 h.2.2 h.1)
  · rename_i h
    exact iff_of_true rfl (fun hi hj hb => h ⟨hb,hi,hj⟩)

theorem score_iff (σ : Fin t.n → Bool) :
    t.score σ = t.m ↔ independent t.bad t.m σ := by
  unfold score independent
  rw [← t.clean]
  by_cases e : t.violations σ = 0
  · simp [e]
  have h : t.n ≤ t.n * t.violations σ :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e)
  have := t.small
  omega

theorem violations_bound (σ : Fin t.n → Bool) : t.violations σ ≤ t.n * t.n := by
  calc
    _ ≤ ∑ _ : Fin t.n, ∑ _ : Fin t.n, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => by unfold hit; split <;> simp))
    _ = _ := by simp

theorem score_bound (σ : Fin t.n → Bool) : t.score σ ≤ t.n + t.n * (t.n * t.n) :=
  Nat.add_le_add (by simpa only [Fintype.card_fin] using weight_le σ)
    (Nat.mul_le_mul_left _ (t.violations_bound σ))

theorem assignments : Fintype.card (Fin t.n → Bool) < 2^(t.n+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end Task

structure MultiGraph where
  n : ℕ
  edge : Fin n → Fin n → ℕ

namespace MultiGraph

def Z (G : MultiGraph) (w : Bool → Bool → ℕ) :=
  ∑ σ : Fin G.n → Bool, ∏ i, ∏ j, (w (σ i) (σ j))^(G.edge i j)

def matrix (a b : Bool) : ℕ := if a && b then 2 else 1

def encode (G : MultiGraph) :=
  push (unary G.n) (square (fun i j => unary (G.edge i j)))

def target (G : MultiGraph) := (G.Z matrix).bits

theorem injective : Function.Injective encode := by
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  obtain ⟨hn,he⟩ := push_eq.mp h
  have e : n = m := unary_eq.mp hn
  subst m
  have eq : a = b := funext fun i => funext fun j =>
    unary_eq.mp (congrFun (congrFun (square_injective he) i) j)
  subst b
  rfl

variable (t : Task)

def cloned : MultiGraph where
  n := t.n
  edge i j := (t.n+1) * ((if i = j then 1 else 0) + if t.bad i j then t.n else 0)

theorem evaluation : (cloned t).Z matrix = packed (t.n+1) t.score := by
  unfold Z packed
  change (∑ σ : Fin t.n → Bool, ∏ i : Fin t.n, ∏ j : Fin t.n, (matrix (σ i) (σ j))^((cloned t).edge i j)) = _
  apply Finset.sum_congr rfl
  intro σ _
  have point (i j : Fin t.n) : (matrix (σ i) (σ j))^((cloned t).edge i j) =
      ((2 : ℕ)^(t.n+1))^((if i = j then (if σ i then 1 else 0) else 0)
        + t.n * t.hit σ i j) := by
    rw [← pow_mul]
    by_cases h : i = j
    · subst j
      cases hi : σ i <;> by_cases hb : t.bad i i <;> simp [matrix,Task.hit,cloned,hi,hb]
    · cases hi : σ i <;> cases hj : σ j <;> by_cases hb : t.bad i j <;>
        simp [matrix,Task.hit,cloned,h,hi,hj,hb]
  simp only [point, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem extract : (cloned t).Z matrix / 2^((t.n+1)*t.m) % 2^(t.n+1) = t.eval := by
  rw [evaluation]
  refine (packed_digit _ _ _ t.assignments t.score_iff).trans ?_
  exact congrArg (fun F => @models (Fin t.n → Bool) F (independent t.bad t.m))
    (Subsingleton.elim _ _)

theorem output_size : (target (cloned t)).length ≤
    (t.n+1) * ((t.n + t.n * (t.n * t.n))+1) := by
  rw [target,evaluation]
  exact packed_size _ _ t.score t.assignments t.score_bound

end MultiGraph
end Holant.Cook
