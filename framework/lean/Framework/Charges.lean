import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Positivity

/-! Signed multiplicities for a letter involution. We keep a redundant
integer coordinate on both ends of a two-cycle and one parity coordinate
on each fixed point. This description avoids choosing orbit representatives. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Charge
open Finset
variable {I A B : Type} [DecidableEq I] (τ : I → I)

abbrev Group (I : Type) := (I → ℤ) × (I → ZMod 2)

def letter (v : I) : Group I :=
  (fun i => (if v=i then 1 else 0) - (if τ v=i then 1 else 0),
   fun i => if τ i=i then (if v=i then 1 else 0) else 0)

theorem opposite (h : Function.Involutive τ) (v : I) :
    letter τ (τ v) = -letter τ v := by
  apply Prod.ext
  · funext i
    simp [letter,h v]
  · funext i
    by_cases k : τ i=i
    · simp [letter,h.eq_iff,k,CharTwo.neg_eq]
    · simp [letter,k]

def total [Fintype A] (x : A → I) : Group I := ∑ a, letter τ (x a)

theorem concat [Fintype A] [Fintype B] (x : A → I) (y : B → I) :
    total τ (Sum.elim x y)=total τ x + total τ y := by
  simp [total,Fintype.sum_sum_type]

theorem cancel [Fintype A] (h : Function.Involutive τ) (x : A → I) :
    total τ (τ ∘ x) = -total τ x := by
  simp [total,opposite τ h]

def number [Fintype A] (x : A → I) (i : I) := #{a | x a=i}

theorem signed [Fintype A] (h : Function.Involutive τ) (x : A → I) (i : I) :
    (total τ x).1 i = (number x i:ℤ) - (number x (τ i):ℤ) := by
  simp only [total,Prod.fst_sum,Finset.sum_apply,letter,h.eq_iff,sum_sub_distrib,sum_boole,number]

theorem parity [Fintype A] (x : A → I) {i : I} (h : τ i=i) :
    (total τ x).2 i = (number x i : ZMod 2) := by
  simp only [total,Prod.snd_sum,Finset.sum_apply,letter,h,↓reduceIte,sum_boole,number]

theorem multiplicity [Fintype A] [Fintype B] (x : A → I) (y : B → I) (i : I) :
    number (Sum.elim x y) i = number x i + number y i := by
  simp only [number,card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem flipped [Fintype A] (h : Function.Involutive τ) (x : A → I) (i : I) :
    number (τ ∘ x) i=number x (τ i) := by
  simp only [number,Function.comp_apply,h.eq_iff]

theorem shuffle [Fintype A] [Fintype B] {x : A → I} {y : B → I}
    (h : ∀ i, number x i=number y i) : ∃ e : A ≃ B, y ∘ e=x := by
  let f := fun i => Fintype.equivOfCardEq
    (show Fintype.card {a // x a=i}=Fintype.card {b // y b=i} by
      rw [Fintype.card_subtype,Fintype.card_subtype];exact h i)
  exact ⟨Equiv.ofFiberEquiv f,funext fun a => (f (x a) ⟨a,rfl⟩).property⟩

theorem spell [Fintype I] (n : I → ℕ) :
    ∃ x : ((i : I) × Fin (n i)) → I, ∀ i, number x i=n i := by
  refine ⟨fun u => u.1,fun i => ?_⟩
  rw [number,card_filter,Fintype.sum_sigma]
  rw [Finset.sum_eq_single_of_mem i (mem_univ _) ?_]
  · simp
  intro j _ h
  simp [h]

end Holant.Framework.Charge
