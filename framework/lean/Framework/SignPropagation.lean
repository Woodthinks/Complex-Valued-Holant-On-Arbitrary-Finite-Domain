import Framework.OrientationList

/-! Finite propagation of one bit on a graph with an XOR relation on every edge. After at most twice the number of vertices, the reachable signed vertices form a closed set. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace Holant.Framework.Incidence
open Realification

variable {A : Type} [Fintype A]

theorem settles (T : Finset A → Finset A) (h : ∀ a, a ⊆ T a)
    (a : Finset A) (u : a.Nonempty) :
    T (T^[Fintype.card A] a)=T^[Fintype.card A] a := by
  have g (n : ℕ) : T (T^[n] a)=T^[n] a ∨ n < (T^[n] a).card := by
    induction n with
    | zero => exact .inr (Finset.card_pos.mpr u)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with p|k
      · left;rw [p,p]
      by_cases z : T (T^[n] a)=T^[n] a
      · left;rw [z,z]
      exact .inr (lt_of_le_of_lt k (Finset.card_lt_card (ssubset_of_subset_of_ne (h _) (Ne.symm z))))
  exact (g _).resolve_right (not_lt.mpr (Finset.card_le_univ _))

variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype E] [Fintype V] [DecidableEq V]
variable (d : E → Bool)

def step (S : Finset (V × Bool)) : Finset (V × Bool) :=
  S ∪ (((Finset.univ : Finset ((E × Bool) × Bool)).filter
    (fun p => (owner G p.1,p.2) ∈ S)).image
      fun p => (owner G (p.1.1,!p.1.2),p.2 ^^ d p.1.1))

def spread (v : V) (b : Bool) (n : ℕ) := (step G d)^[n] {(v,b)}

def reach (v : V) (b : Bool) := spread G d v b (2*Fintype.card V)

theorem closed (v : V) (b : Bool) :
    step G d (reach G d v b)=reach G d v b := by
  have h := settles (step G d) (fun S => Finset.subset_union_left) {(v,b)}
    (Finset.singleton_nonempty _)
  rwa [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] at h

theorem seed (v : V) (b : Bool) : (v,b) ∈ reach G d v b := by
  suffices ∀ n, (v,b) ∈ spread G d v b n from this _
  intro n
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n t =>
    rw [spread,Function.iterate_succ_apply']
    exact Finset.mem_union_left _ t

end Holant.Framework.Incidence
