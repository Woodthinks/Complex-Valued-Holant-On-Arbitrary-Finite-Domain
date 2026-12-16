import Holant.CookSensors
import Holant.CookGraph

/-!
# Weighted graphs for product tests

The seven edge multisets share all vertices. Replicating each
multiset a prescribed number of times gives a mixed power sum as a
single unpinned graph partition function.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook
open scoped Classical

variable {I : Type}

abbrev Multiplicities (V : Type) := V × V → ℕ

def energy {V : Type} [Fintype V] (W : Matrix I I ℝ) (σ : V → I)
    (L : Multiplicities V) := ∏ e, W (σ e.1) (σ e.2) ^ L e

def MultiGraph.partition [Fintype I] (G : MultiGraph) (W : Matrix I I ℝ) :=
  ∑ σ : Fin G.n → I, energy W σ (fun e => G.edge e.1 e.2)

namespace PairModel

section Laws
variable {V : Type} [Fintype V] [DecidableEq V] (W : Matrix I I ℝ) (σ : V → I)

def atom (i j : V) : Multiplicities V := fun e => if e = (i,j) then 1 else 0

theorem atom_count (i j : V) : ∑ e, atom i j e = 1 := by simp [atom]

theorem energy_atom (i j : V) : energy W σ (atom i j) = W (σ i) (σ j) := by
  unfold energy
  rw [Finset.prod_eq_single_of_mem (i,j) (Finset.mem_univ _)]
  · simp [atom]
  · intro e _ h
    simp [atom,h]

omit [DecidableEq V] in
theorem energy_add (L M : Multiplicities V) :
    energy W σ (L + M) = energy W σ L * energy W σ M := by
  simp [energy,pow_add,Finset.prod_mul_distrib]

omit [DecidableEq V] in
theorem energy_multiple (n : ℕ) (L : Multiplicities V) :
    energy W σ (n • L) = energy W σ L ^ n := by
  simp only [energy,← Finset.prod_pow,Pi.smul_apply,smul_eq_mul,pow_mul']

omit [DecidableEq V] in
theorem energy_sum {J : Type} [Fintype J] (L : J → Multiplicities V) :
    energy W σ (∑ j, L j) = ∏ j, energy W σ (L j) := by
  simp only [energy,Finset.sum_apply,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

end Laws

variable (t : Task)

abbrev Vertex := Fin (t.n+2)
def left : Vertex t := 0
def right : Vertex t := (0 : Fin (t.n+1)).succ
def point (i : Fin t.n) : Vertex t := i.succ.succ

def spins : State t I ≃ (Vertex t → I) where
  toFun s := Fin.cons s.1 (Fin.cons s.2.1 s.2.2)
  invFun f := (f (left t), f (right t), fun i => f (point t i))
  left_inv s := by simp [left,right,point]
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [left]
    · refine Fin.cases ?_ (fun k => ?_) j <;> simp [right,point]

def pairLinks (e : Arc t) : Multiplicities (Vertex t) :=
  if t.bad e.1 e.2 then atom (point t e.1) (point t e.2) + atom (left t) (left t)
  else atom (point t e.1) (left t) + atom (point t e.2) (left t)

def links : Sensor → Multiplicities (Vertex t)
  | .anchorA => atom (left t) (left t)
  | .anchorB => atom (right t) (right t)
  | .anchors => atom (left t) (right t)
  | .diagonal => ∑ i, atom (point t i) (point t i)
  | .first => ∑ i, atom (point t i) (left t)
  | .second => ∑ i, atom (point t i) (right t)
  | .pairs => ∑ e, pairLinks t e

def budget := t.n*t.n*2+t.n+1

theorem links_budget (c : Sensor) : ∑ e, links t c e ≤ budget t := by
  have pairs (e : Arc t) : ∑ j, pairLinks t e j = 2 := by
    unfold pairLinks
    split <;> simp only [Pi.add_apply,Finset.sum_add_distrib,atom_count]
  unfold budget
  cases c <;> simp only [links,atom_count,Finset.sum_apply]
  all_goals first | omega | rw [Finset.sum_comm]
  all_goals
    simp [atom_count,pairs,Arc,Fintype.card_prod]
    omega

theorem cost (W : Matrix I I ℝ) (s : State t I) (c : Sensor) :
    energy W (spins t s) (links t c) = observe t W s c := by
  have pairs (e : Arc t) : energy W (spins t s) (pairLinks t e) =
      replaced t W s.1 s.2.2 e := by
    unfold pairLinks replaced
    split <;> simp [energy_add,energy_atom,spins,left,point,reference]
  cases c <;> simp only [links,observe,energy_sum,energy_atom,pairs]
  all_goals simp [spins,left,right,point]

def graph (k : Sensor → ℕ) : MultiGraph where
  n := t.n+2
  edge i j := (∑ c, k c • links t c) (i,j)

theorem moments [Fintype I] (W : Matrix I I ℝ) (k : Sensor → ℕ) :
    (graph t k).partition W = ∑ s : State t I, ∏ c, (observe t W s c)^k c := by
  change (∑ σ : Vertex t → I, energy W σ (∑ c, k c • links t c)) = _
  rw [← (spins t).sum_comp (fun σ => energy W σ (∑ c, k c • links t c))]
  simp only [energy_sum,energy_multiple,cost]

end PairModel
end Holant.Cook
